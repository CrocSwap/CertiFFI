# SPDX-License-Identifier: Apache-2.0
"""Runs the command on inputs that `paths` and `plain` write here from a few instruction words, some of them changed afterwards. No Lean."""
import contextlib
import functools
import io
import re
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check, paths, plain, steps
from .test_shifted import program, RET

WORDS = {   # each ends with a return
    'signed': [0xd503233f, 0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0xd50323bf],  # PACIASP, STP, MOV, LDP, AUTIASP
    'place': [0xf8617803, 0x8b010c04, 0x8b020842, 0x8b030042, 0xf8217802, 0xf9000483, 0xf9400000, 0xca000040],
    'turn': [0xb40001a2, 0xd1000443, 0xd2800026, 0x8b030004, 0x52800b45, 0xd503201f, 0xaa0203e0, 0xd1000442, 0xcb0000c0, 0x38626823, 0x4a050063, 0x38206883, 0xb5ffff42],
    'ready': [0xaa0003e2, 0xb9400400, 0x51000400, 0x6b00003f, 0x54000068, 0x52800000, 0xd65f03c0, 0x39406041, 0x52800020, 0x71001c3f, 0x54ffff80, 0xa9408440, 0xf9400421, 0xeb00003f, 0x1a9f87e0, 0x11000800],
    'frame': [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0003f3, 0xb9400660, 0xf9400bf3, 0xa8c27bfd],
    'draw': [0xa9400400, 0xb40000a1, 0x8b000800, 0xf1000421, 0x91000400, 0x54ffffa1],
}
WORDS['signed_cuts'] = WORDS['signed']
CUTS = {'signed_cuts': ['--cut', '1', '--cut', '4'], 'turn': ['--cut', '6'], 'draw': ['--cut', '2']}


@functools.cache
def written(name, count=0):
    """Paths.lean and Plain.lean of a function. `count`: a straight path of so many additions."""
    words = [0x91000400 | i % 7 | (i + 1) % 7 << 5 for i in range(count)] or WORDS[name]
    with TemporaryDirectory() as tmp:
        elf = Path(tmp) / 'input'
        elf.write_bytes(program([*words, RET]))
        options = ['--elf', str(elf), '--function', 'f', '--out', tmp, *CUTS.get(name, [])]
        subprocess.run([sys.executable, '-B', '-m', paths.__name__, *options], check=True, capture_output=True)
        with contextlib.redirect_stdout(io.StringIO()):
            plain.main(options)
        return {f: (Path(tmp) / 'OpenDoor' / 'f' / f).read_text() for f in ('Paths.lean', 'Plain.lean')}


class StepsTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.folder = self.root / 'OpenDoor' / 'f'
        self.folder.mkdir(parents=True)
        self.plain = self.folder / 'Plain.lean'
        self.dest = self.folder / 'Steps.lean'
        self.dest.write_text('obsolete\n')
        self.inputs_from('place')
        self.lines = self.plain.read_text().splitlines()
        self.pos = next(i for i, line in enumerate(self.lines)
                        if line.startswith('theorem after1_g '))

    def generate(self, fn='f'):
        return subprocess.run([sys.executable, '-I', steps.__file__,
                               '--function', fn, '--out', str(self.root)],
                              cwd=self.root, text=True, capture_output=True)

    def reject(self, reason):
        self.plain.write_text('\n'.join(self.lines)+'\n')
        result = self.generate()
        self.assertEqual(result.returncode, 3)
        self.assertIn('f path0 after1 skipped: ' + reason, result.stdout)
        self.assertFalse(self.dest.exists())

    def inputs_from(self, fn, edit=lambda s: s):
        for name, text in written(fn).items():
            (self.folder / name).write_text(edit(text))

    def test_signed(self):
        self.inputs_from('signed')
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        step = self.dest.read_text().split('theorem step ')[1]
        head = step.split(':= by')[0]
        self.assertIn('(sign : Pac.Signing (seeReset s).regs) (t : StateSnap)', head)
        self.assertIn('(link0 : lr0 = Pac.linkAt s (t.g[30]) t.sp)', head)
        self.assertIn('(user0 : ∀ i, Pac.topBit s ≤ i → (t.g[30]).getLsbD i = false)', head)
        self.assertIn('(link4 : hi3 = Pac.linkAt s lr4 ((t.sp - 16#64) + 16#64))', head)
        self.assertIn('(user4 : ∀ i, Pac.topBit s ≤ i → lr4.getLsbD i = false)', head)
        self.assertNotIn('after', head)
        self.assertIn('(fun u => atSnap s t u ∧ Pac.SameKey s u)', head)
        self.assertIn(' v ∧ Pac.SameKey s v)', head)
        self.assertIn('refine body l good det s P sign t lr0 lo3 hi3 lr4 ', step)

    def test_signed_cuts(self):
        # The middle path saves the signed word but neither signs nor checks it.
        self.inputs_from('signed_cuts')
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        middle = self.dest.read_text().split('theorem step ')[2].split(':= by')[0]
        self.assertIn('Pac.Signing', middle)
        self.assertEqual(middle.count('Pac.SameKey'), 2)
        self.assertNotIn('Pac.linkAt', middle)

    def test_bad_signed_header(self):
        original = written('signed')['Paths.lean']
        link, user, span = re.findall(r'^    \((?:link0|user0|span1) : .*\n', original, re.M)
        for old, new, reason in [
                (link, '', 'conditions differ'),
                (user, '', 'conditions differ'),
                (user, user * 2, 'conditions differ'),
                (link + user, user + link, 'out of order'),
                (user + span, span + user, 'out of order'),
                (span, '', 'conditions differ'),
                (span, span.replace('span1', 'extra1') + span, 'conditions differ'),
                ('(lr0 : BitVec 64) (lo3', '(lr0 : BitVec 32) (lo3', '64-bit link'),
                ('lr0 = Pac.linkAt', 'lr0 ≠ Pac.linkAt', 'expected link0'),
                ('lr4.getLsbD i = false', 'lr4.getLsbD i = true', 'expected user4'),
                (' ∧ Pac.SameKey s u', '', 'Pac.SameKey'),
                (' ∧ Pac.SameKey s v', '', 'Pac.SameKey'),
                ('(sign : Pac.Signing (seeReset s).regs) ', '', 'Pac.SameKey')]:
            with self.subTest(old=old, new=new):
                self.inputs_from('signed')
                self.dest.write_text('obsolete\n')
                prefix, body = original.split('theorem body ', 1)
                self.assertIn(old, body)
                (self.folder / 'Paths.lean').write_text(prefix + 'theorem body ' + body.replace(old, new, 1))
                result = self.generate()
                self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
                self.assertIn(reason, result.stdout)
                self.assertFalse(self.dest.exists())

    def test_path_header_spacing(self):
        for header in ['namespace path1 ', 'namespace  path1', 'namespace path1 -- exit']:
            with self.subTest(header=header):
                self.inputs_from('turn', lambda s: s.replace('namespace path1\n', header+'\n'))
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertEqual(self.dest.read_text().count('theorem step '), 4)

    def test_unsupported_path_header(self):
        self.inputs_from('turn', lambda s: s.replace('namespace path1\n', 'namespace path1 /- exit -/\n'))
        result = self.generate()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('path1', result.stdout + result.stderr)

    def test_vector_sections(self):
        # The tool writes such a section for each vector instruction.
        self.inputs_from('turn', lambda s: s.replace('namespace path1\n', 'namespace vector38\nend vector38\nnamespace path1\n'))
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.dest.read_text().count('theorem step '), 4)

    def test_single_sections(self):
        # And one for a load with acquire, or a signed load that moves its pointer.
        self.inputs_from('turn', lambda s: s.replace('namespace path1\n', 'namespace single7\nend single7\nnamespace path1\n'))
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.dest.read_text().count('theorem step '), 4)

    def test_function_named_like_a_path(self):
        new = self.root / 'OpenDoor' / 'path1'
        new.mkdir()
        for name, text in written('turn').items():
            (new / name).write_text(re.sub(r'\bOpenDoor\.f\b', 'OpenDoor.path1', text).replace('Steps.f', 'Steps.path1'))
        result = self.generate('path1')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((new / 'Steps.lean').read_text().count('theorem step '), 4)

    def test_number_before_other_methods(self):
        for n in ('5#64', '5'):
            with self.subTest(n=n):
                self.inputs_from('place')
                row = self.lines[self.pos+1]
                new = row.split('setIfInBounds')[0] + f'setIfInBounds 4 ({n}) := by'
                text = self.plain.read_text().replace(row, new)
                text = text.replace('(after2 img t d0).g[3]', '((after2 img t d0).g[4].rotateRight 3)')
                self.plain.write_text(text)
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn(f'({n}).rotateRight 3', self.dest.read_text().split('theorem step')[0])

    def test_nested_guard(self):
        # cmp; cset; cmp; b.cond. Inverting the outer branch must
        # preserve the predicate that produced the compared register.
        for code, inner, outer in [('0', '=', '≠'), ('1', '≠', '='), ('8', '<', '≤')]:
            with self.subTest(code=code):
                self.inputs_from('ready', lambda s: s.replace('condHolds 8 fl', f'condHolds {code} fl'))
                s = self.plain.read_text()
                s = s.replace('(after1 img t d1).fl = (after0 img t).fl',
                              '(after1 img t d1).fl = some (FlagValue.arithmetic true d1 1#32)')
                s = s.replace('((after1 img t d1).g[0].setWidth 32) - 1#32',
                              f'if condHolds {code} ((after1 img t d1).fl.getD 0#4) then 0#32 else 1#32')
                self.plain.write_text(s)
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout)
                guards = [x for x in self.dest.read_text().splitlines() if '(guard4 :' in x]
                condition = '1#32 < d1' if code == '8' else f'd1 {inner} 1#32'
                self.assertTrue(any(f' {outer} ' in x and f'decide ({condition})' in x for x in guards), guards)

    def test_narrowing_needs_a_word(self):
        # A zero extended halfword still needs conversion to a word.
        s = self.plain.read_text()
        s = s.replace('(d0) := by', "((d0.extractLsb' 0 16).setWidth 64) := by")
        s = s.replace('(after2 img t d0).g[3]', '(((after2 img t d0).g[3].setWidth 32).signExtend 64)')
        self.plain.write_text(s)
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue(any("extractLsb' 0 16" in line and '.setWidth 32' in line
                            for line in self.dest.read_text().splitlines() if 'have g_2_3 :' in line))

    def test_narrowing_of_words(self):
        # A difference of two words is a word, two words side by side aren't.
        for value, short in [('d0 - d0', True), ('d0 ++ d0', False)]:
            with self.subTest(value=value):
                self.inputs_from('place', lambda s: s.replace('(d0 : BitVec 64)', '(d0 : BitVec 32)'))
                s = self.plain.read_text().replace('(d0) := by', f'(({value}).setWidth 64) := by')
                s = s.replace('(after2 img t d0).g[3]', '(((after2 img t d0).g[3].setWidth 32).signExtend 64)')
                self.plain.write_text(s)
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout)
                line = next(l for l in self.dest.read_text().splitlines() if 'have g_2_3 :' in l)
                self.assertIn(f'({value})', line)
                self.assertEqual('.setWidth 32' in line, not short, line)

    def test_pair_with_new_base(self):
        # ldp x0, x1, [x9], #16 writes three registers.
        old = '(t.g.setIfInBounds 0 lo0).setIfInBounds 1 hi0'
        for last, code in [('9 (t.g[9] + 16#64)', 0), ('1 (t.g[9] + 16#64)', 3)]:
            with self.subTest(last=last):
                self.inputs_from('draw', lambda s: s.replace(old + ' := by', f'({old}).setIfInBounds {last} := by'))
                result = self.generate()
                self.assertEqual(result.returncode, code, result.stdout)
                if code:
                    self.assertIn('duplicate destination', result.stdout)
                else:
                    self.assertIn('t.g[9] + 16#64', self.dest.read_text())

    def test_stp_nonnegative_offset(self):
        for imm in (0, 2, 63):
            with self.subTest(imm=imm):
                self.inputs_from('frame', lambda s: s.replace('⟨1, 124, 30, 31, 29⟩',
                                                                   f'⟨1, {imm}, 30, 31, 29⟩'))
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn(f'SpanAt P (t.sp + {8*imm}#64) 16 16', self.dest.read_text())

    def test_missing_equation(self):
        del self.lines[self.pos+1]
        self.reject('missing Plain equation after1_g')

    def test_swapped_equations(self):
        a, b = self.pos+1, self.pos+6
        self.lines[a], self.lines[b] = self.lines[b], self.lines[a]
        self.reject('Plain equation out of order at after1_g')

    def test_unknown_operation(self):
        i = self.pos+1
        self.lines[i] = self.lines[i].replace('setIfInBounds', 'mystery')
        self.reject('unsupported g expression @.g.mystery')

    def test_missing_proof(self):
        del self.lines[self.pos+2]
        self.reject('missing or malformed Plain proof after1_g')

    def test_number_before_dot(self):
        # Lean reads 5#64.setWidth as a broken decimal number.
        self.assertEqual(steps.before_dot('5#64'), '(5#64)')
        self.assertEqual(steps.before_dot('t.g[2]'), 't.g[2]')
        proof = steps.PathProof('path0', '', '')
        proof.inputs = {}
        proof.values['1'] = dict(proof.values['t'], **{'g[19]': '4294967295#64'})
        value, _ = proof.subst('(@.g[19].setWidth 32).setWidth 64', '1')
        self.assertEqual(value, '((4294967295#64).setWidth 32).setWidth 64')

    def test_missing_file(self):
        self.plain.unlink()
        result = self.generate()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Plain.lean', result.stderr)
        self.assertFalse(self.dest.exists())

    def test_partial_failure(self):
        self.inputs_from('turn')
        self.plain.write_text(self.plain.read_text().replace('theorem after0_g ', 'theorem missing ', 2))
        dest = self.dest
        result = self.generate()
        self.assertEqual(result.returncode, 3)
        for path in ('path0', 'path1'):
            self.assertIn('f '+path+' after0 skipped: missing', result.stdout)
            self.assertNotIn('namespace '+path, dest.read_text())
        for path in ('path2', 'path3'):
            self.assertIn('namespace '+path, dest.read_text())
        self.assertEqual(dest.read_text().count('theorem step '), 2)
        self.assertIn('f: 2 of 4 paths have a step.', result.stdout)

    def test_incomplete_namespace(self):
        self.inputs_from('turn')
        self.plain.write_text(self.plain.read_text().replace('end path1', '', 1))
        result = self.generate()
        self.assertEqual(result.returncode, 3)
        self.assertIn('path1 body skipped: Plain: duplicate or incomplete', result.stdout)
        self.assertNotIn('namespace path1', self.dest.read_text())
        self.assertEqual(self.dest.read_text().count('theorem step '), 3)

    def test_unknown_qualified_name(self):
        i = self.pos + 1
        self.lines[i] = self.lines[i].replace('.setIfInBounds 4 (', '.setIfInBounds 4 (BitVec.mystery ')
        self.reject('unsupported g expression')

    def test_image_store(self):
        # Feed the page-relative result into the second store of place.
        line = self.lines[self.pos+1]
        self.lines[self.pos+1] = line.split('setIfInBounds')[0] + 'setIfInBounds 4 (site img 1) := by'
        self.plain.write_text('\n'.join(self.lines))
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout)
        out = self.dest.read_text()
        self.assertIn('def value1_4 (img : Image)', out)
        self.assertIn('def mem5 (img : Image)', out)
        self.assertIn('ReadOK s (mem5 img t d0)', out)

    def test_vector_index(self):
        # Synthetic address operand without a scalar lemma in this generator.
        path = self.folder / 'Paths.lean'
        path.write_text(path.read_text().replace('regOffsetG 1 3 3', 'rdNG 64 1'))
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout)
        out = self.dest.read_text()
        self.assertIn('rdNG 64 1 (regs3 t d0)', out)
        self.assertIn('have vector_3', out)
        self.assertNotIn('after', out.split('theorem step ')[1].split(':= by')[0])

    def test_adrp_destination(self):
        rd = '(AddressRelative.Adrp.operands (⟨1, 0, 6⟩)).Rd.toNat'
        self.page_inputs(rd)
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn('private theorem dest0 : '+rd+' = 6 := rfl', self.dest.read_text())

    def test_compare_and_test_branches(self):
        self.inputs_from('turn')
        path = self.folder / 'Paths.lean'
        path.write_text(path.read_text().replace('cbzIsZero 1 2 t.g', 'cbzIsZero 0 2 t.g')
                        .replace('(!cbzIsZero 1 2 (after11 img t d9).g)', 'tbzIsZero 1 1 2 (after11 img t d9).g'))
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout)
        out = self.dest.read_text()
        self.assertIn('t.g[2].setWidth 32 = 0#32', out)
        self.assertIn('t.g[2].setWidth 32 ≠ 0#32', out)
        self.assertIn('.getLsbD 33 = false', out)
        self.assertIn('.getLsbD 33 = true', out)

    def page_inputs(self, register=6):
        # A page address and two loads behind it, with a +1 page relocation.
        # x6 retains the page so the result also depends on img.
        paths = ['namespace path0']
        plain = ['namespace path0']
        args = '(img : Image) (t : StateSnap)'
        vals = ''
        prev = 't'
        guards = []
        for i, (j, value) in enumerate(((register, '((site img 0) &&& 18446744073709547520#64) + 4096#64'),
                                        (1, 'd1'), (0, 'd2'))):
            if i:
                args += f' (d{i} : BitVec 64)'
                vals += f' d{i}'
                base = 6 if i == 1 else 1
                off = 24 if i == 1 else 0
                addr = f'(baseOf {prev}.g {prev}.sp {base} + BitVec.ofInt 64 ({off}))'
                guards.extend([f'    (span{i} : SpanAt P {addr} 8 8)',
                               f'    (perm{i} : ReadOK s {prev}.V {addr} 8 d{i})'])
            state = f'(after{i} img t{vals})'
            fields = {k: prev+'.'+k for k in ('g','sp','fl','V')}
            fields['g'] += f'.setIfInBounds {j} ({value})'
            paths.extend([f'def after{i} {args} : StateSnap :=', '  ⟨'+', '.join(fields.values())+'⟩'])
            for k, v in fields.items():
                plain.extend([f'theorem after{i}_{k} {args} :', f'    {state}.{k} = {v} := by',
                              f'  delta after{i}', '  with_reducible rfl'])
            prev = state
        paths.extend(['theorem body {img : Image} {plan : AccessPlan} {E : Env}',
                      '    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)',
                      '    (s : State) (P : BitVec 64 → Prop) '+args.split(' ',3)[3],
                      *guards])
        paths[-1] += ' :'
        paths.extend(['    RecordedContractN plan E P 3 (site img 0) (site img 3)',
                      '      (atSnap s t) (atSnap s (out img t d1 d2)) := by', 'end path0'])
        plain.append('end path0')
        self.plain.write_text('\n'.join(plain))
        (self.folder / 'Paths.lean').write_text('\n'.join(paths))

    def test_page_pointer(self):
        self.page_inputs()
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        out = self.dest.read_text()
        self.assertIn('def value0_6 (img : Image)', out)
        self.assertIn('def regs (img : Image)', out)
        self.assertIn('((value0_6 img t) + 24#64)', out)
        self.assertIn('ReadOK s t.V d1 8 d2', out)
        self.assertIn('regs img t d1 d2', out)

    def test_long_path(self):
        # More instructions than Python allows nested calls. The test program has room for 1,024.
        # `paths` cuts such code by itself, so there may be several paths: each one needs its step.
        for name, text in written('long', 1020).items():
            (self.folder / name).write_text(text)
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout[-300:] + result.stderr[-300:])
        count = re.search(r'^f: (\d+) of (\d+) paths have a step\.', result.stdout, re.M)
        self.assertEqual(count[1], count[2], result.stdout)
        self.assertEqual(self.dest.read_text().count('theorem step '), int(count[1]))

    def test_check_reads_the_file(self):
        # `check` refuses words in each file of the author. What `steps` writes has to pass its own reader.
        (self.root / 'OpenDoor' / 'f.lean').write_text('module\n')
        (self.folder / 'Proof.lean').write_text('module\npublic import OpenDoor.f.Steps\n')
        (self.folder / 'Example.lean').write_text('module\npublic import OpenDoor.f.Proof\n')
        for fn in WORDS:
            with self.subTest(fn=fn):
                self.inputs_from(fn)
                result = self.generate()
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(self.dest, check.sources(self.root, 'f'))
        # The one macro line passes only in front of an `open`.
        text = self.dest.read_text()
        self.assertEqual(text.count(check.BOUNDS + '\nopen '), 1)
        self.dest.write_text(text.replace(check.BOUNDS + '\n', check.BOUNDS + '\nset_option autoImplicit false\n'))
        with self.assertRaisesRegex(SystemExit, r'Steps\.lean contains `macro_rules`'):
            check.sources(self.root, 'f')

    def test_the_old_file_is_kept(self):
        old = self.dest.with_name('Steps.lean.old')
        result = self.generate()
        self.assertIn('Steps.lean.old', result.stdout)
        self.assertEqual(old.read_text(), 'obsolete\n')
        text = self.dest.read_text()
        result = self.generate()              # the same again: nothing is touched
        self.assertIn('already the same', result.stdout)
        self.assertEqual(old.read_text(), 'obsolete\n')
        self.assertEqual(self.dest.read_text(), text)
        self.plain.unlink()
        self.assertNotEqual(self.generate().returncode, 0)
        self.assertFalse(self.dest.exists())
        self.assertEqual(old.read_text(), text)

    def test_fresh_output(self):
        result = self.generate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        output = self.dest.read_text()
        self.assertIn('t.g[1] <<< 3', output)
        self.assertNotIn('#print', output)
        self.assertNotIn('after', output.split('theorem step ')[1].split(':= by')[0])


if __name__ == '__main__':
    unittest.main()
