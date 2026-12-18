/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.Observed.VisibleRows
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User.Lanes
namespace CertiFFI.Card.Rules.Release.Observed
open IsaWitness.Release.Observed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
public section

theorem uniqueRoles : (roles.map Prod.fst).Nodup := by decide +kernel

private theorem unique {ls : List (Form × Kind)} {op : Form} {k l : Kind}
    (nd : (ls.map Prod.fst).Nodup) (h : (op,k) ∈ ls) (g : (op,l) ∈ ls) : k = l := by
  induction ls with
  | nil => cases h
  | cons a tl ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp h with eq|hs
    · subst a
      rcases List.mem_cons.mp g with e|gs
      · exact (congrArg Prod.snd e).symm
      · exact (nd.1 (List.mem_map.mpr ⟨_,gs,rfl⟩)).elim
    rcases List.mem_cons.mp g with e|gs
    · subst a
      exact (nd.1 (List.mem_map.mpr ⟨_,hs,rfl⟩)).elim
    exact ih nd.2 hs gs

theorem bankBound {op : Form} {w : BitVec 32} {a b : UserRegs}
    (h : bank op w a b) {k : Kind} (role : (op,k) ∈ roles) :
    (operands k w (structureTargets w)).allows a b := by
  rcases h with rfl | ⟨l,other,allow⟩
  · exact Mask.preserved _ _
  · have eq := unique uniqueRoles other role
    subst l
    exact allow

theorem ld2Frame {a b : UserRegs}
    (h : bank .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb 0x0d608420 a b) :
    a.pc = b.pc ∧ a.sp = b.sp ∧ a.fpStatus = b.fpStatus ∧
    (∀ i, a.gpr i = b.gpr i) ∧ (∀ j, j ≠ 0 → j ≠ 1 → a.vlow j = b.vlow j) := by
  have p := bankBound (k := .structureLoad) h (by decide +kernel)
  have pc := congrArg UserRegs.pc p.1
  have sp := congrArg UserRegs.sp p.1
  have fp := congrArg UserRegs.fpStatus p.1
  refine ⟨pc,sp,fp,
    fun i => p.2.1 i (by change i.val ∉ ([] : List Nat); simp),?_⟩
  intro j zero one
  apply p.2.2
  change j ∉ ([0,1] : List (Fin 32))
  simp [zero,one]

theorem pairFrame {a b : UserRegs}
    (h : bank .ldp_gen_aarch64_instrs_memory_pair_general_offset 0xa9401424 a b) :
    a.gpr 1 = b.gpr 1 ∧ a.gpr 3 = b.gpr 3 ∧ (∀ i, a.vlow i = b.vlow i) := by
  have p := bankBound (k := .pair) h (by decide +kernel)
  exact ⟨p.2.1 1 (by decide +kernel),p.2.1 3 (by decide +kernel),
    fun i => p.2.2 i (by change i ∉ ([] : List (Fin 32)); simp)⟩

theorem aliases :
    (operands .indexed 0xf8626822 []).xs = [] ∧
    (operands .pair 0xa9401421 []).xs = [5] ∧
    (operands .rmw 0xf8220022 []).xs = [] ∧
    (operands .restored 0xc8a17c22 []).xs = [] ∧
    (operands .scalar 0xf940003f []).xs = [] := by decide +kernel

end
end CertiFFI.Card.Rules.Release.Observed
