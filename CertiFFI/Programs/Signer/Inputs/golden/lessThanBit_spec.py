name = "LessThanBit"
effects = [('ldp', 8, 11, 'b0', 'b1'), ('ldp', 9, 10, 'a0', 'a1'), ('orn', 12, 8, 9), ('sub', 13, 9, 8), ('bic', 8, 8, 9), ('and', 9, 13, 12), ('orn', 13, 11, 10), ('orr', 8, 9, 8), ('sub', 9, 10, 11), ('bic', 10, 11, 10), ('addasr', 8, 9, 8, 63), ('and', 11, 9, 13), ('ldp', 13, 14, 'a2', 'a3'), ('orr', 10, 11, 10), ('bic', 8, 8, 9), ('ldp', 12, 9, 'b2', 'b3'), ('orr', 8, 10, 8), ('sub', 10, 13, 12), ('orn', 11, 12, 13), ('bic', 12, 12, 13), ('addasr', 8, 10, 8, 63), ('and', 11, 10, 11), ('orr', 11, 11, 12), ('bic', 8, 8, 10), ('sub', 10, 14, 9), ('orr', 8, 11, 8), ('orn', 11, 9, 14), ('bic', 9, 9, 14), ('addasr', 8, 10, 8, 63), ('and', 11, 10, 11), ('orr', 9, 11, 9), ('bic', 8, 8, 10), ('orr', 8, 9, 8), ('lsr', 0, 8, 63), ('ret',)]
elf_sha256 = '07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf'
symbol = 'lp_secp256k1_Secp256k1_Words_lessThanBit'
# limb name -> (base register, byte offset): Lean object limbs start at +8
limbs = {**{f'a{i}': (0, 8 + 8 * i) for i in range(4)}, **{f'b{i}': (1, 8 + 8 * i) for i in range(4)}}
tracked = [0, 1, 8, 9, 10, 11, 12, 13, 14, 30]


def bind(image):
    """Use only the pinned function, checked against the declared operand effects."""
    from cardgen import elf_words, check
    code, _, _, _ = elf_words(image, elf_sha256, symbol)
    check(code, effects, limbs)
    return code
