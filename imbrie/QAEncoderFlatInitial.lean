import imbrie.QAEncoderFlat
import imbrie.QAEncoderFlow
import imbrie.QPLiveMRed
import imbrie.QPBXEncFOps

/-! # Isolation of the initial label

At a physical root, connectors are opaque. They may be visited on either
side of the principal and cannot read any label or omit a charge. Thus
the first effective read costs exactly the initial hull, and the entire
remaining discrepancy cost can be computed from the empty set.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Trace.Packed
open QAEncoder.Flat (slim)
variable {L : ℕ}

def First (W : Finset ℤ) (t : Tape) : Prop :=
  ∀ (s : Tape) (E : Finset ℤ), E ⊆ W →
    residual (t ++ s) E = (QPBXFlow.hullLen E + (residual (t ++ s) ∅).1, (residual (t ++ s) ∅).2)

private theorem read_first (W T : Finset ℤ) (t : Tape) : First W (.read W T :: t) := by
  intro s E h
  simp only [List.cons_append, residual, inter_eq_left.mpr h, sdiff_eq_empty_iff_subset.mpr h,
    empty_inter, empty_sdiff, QPBXEncFChk.hullLen_empty, Nat.zero_add]

private theorem wrap_first (W T T' : Finset ℤ) (o : Bool) {t : Tape} (h : First W t) :
    First W (slot o ∅ T T' t) := by
  intro s E he
  simp only [slot, List.cons_append, List.append_assoc, residual, inter_empty, sdiff_empty,
    QPBXEncFChk.hullLen_empty, Nat.zero_add]
  exact h _ E he

private def Silent (t : Tape) : Prop := ∀ s E, residual (t ++ s) E = residual s E

private theorem opq_silent (J T T' A : Finset ℤ) (o : Bool) :
    Silent (coll J (slot o ∅ T T' [plain A])) := by
  have he (E : Finset ℤ) : symmDiff E (∅ : Finset ℤ) = E := symmDiff_bot E
  intro s E
  simp only [coll, slot, plain, List.cons_append, List.nil_append, residual, he, inter_empty,
    sdiff_empty, QPBXEncFChk.hullLen_empty, Nat.zero_add]

private theorem flat_first {m : ℕ} {W : Finset ℤ} (t : Fin (m+1) → Tape)
    (h : First W (t 0)) (hs : ∀ i : Fin m, Silent (t i.succ)) :
    ∀ ks : List (Fin (m+1)), 0 ∈ ks → First W (ks.flatMap t)
  | [], hh => by cases hh
  | i :: ks, hh => by
    rw [List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      intro s E he
      rw [List.append_assoc]
      exact h _ E he
    | succ i =>
      have hk : 0 ∈ ks := (List.mem_cons.mp hh).resolve_left (Ne.symm (Fin.succ_ne_zero i))
      intro s E he
      rw [List.append_assoc, hs i, hs i]
      exact flat_first t h hs ks hk s E he

private theorem shell_first {σ : QPBXT.SInfo L} {cc κ} {S₀ : Finset (Fin L)} {z₀ z₀' : Config L}
    {a : QPBXTC.CLEx L} {m : ℕ} {nums : Fin m → QPBXTC.NumD L}
    {z z' : Fin m → Config L} {as : Fin m → QPBXTC.CLEx L}
    (hs : ∀ i, ∃ e, as i = QPBXTC.CLEx.opq e)
    (cells : QPCodex.CellRule.Cells L) (p : ℕ → Config L) (U : Finset ℤ) (g : QPBXEncF.Gd) (c : ℤ) :
    First (QPBXT.img S₀) (code cells p U g
      (QPBXTC.CLEx.shell σ cc κ S₀ z₀ z₀' a m nums (fun _ => ∅) z z' as).toL [] c) := by
  rw [QPBXTC.CLEx.toL, code]
  refine flat_first _ ?_ ?_ _ ((QPBXEncFOps.topoF_perm _ _).mem_iff.mpr (List.mem_finRange _))
  · rw [Fin.cases_zero, QPBXEncFChk.img_empty']
    apply wrap_first
    rw [code]
    exact read_first _ _ _
  · intro i
    obtain ⟨e,he⟩ := hs i
    rw [Fin.cases_succ, wordFactor, he, QPBXTC.CLEx.toL, QPBXEncFChk.img_empty', code]
    exact opq_silent _ _ _ _ _

theorem initial {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
    {cut : QPBXM.Note L → Bool} {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTC.texShellAtC F γ ω L j i t))
    (cells : QPCodex.CellRule.Cells L) (p : ℕ → Config L) (U : Finset ℤ) (g : QPBXEncF.Gd) (c : ℤ)
    (E : Finset ℤ) (he : E ⊆ QPBXT.img (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t))) :
    let s := code cells p U g (slim a).toL [] c
    (residual s E).1 = QPBXFlow.hullLen E + (residual s ∅).1 := by
  obtain ⟨w, b, z, z', as, _, _, _, hs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell ha
  have h (k) : ∃ e, slim (as k) = QPBXTC.CLEx.opq e := by
    rw [List.mem_singleton.mp (hs k)]; exact ⟨_,rfl⟩
  let σ := QPBXT.sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t
  have hh := shell_first (σ := σ) (cc := 1) (κ := QPBXTC.kz (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t)
    (S₀ := σ.S) (z₀ := w.1) (z₀' := w.2) (a := slim b) (as := fun i => slim (as i)) (nums := QPBXTC.numD (QPT2Cover.St F γ ω L j) i t)
    (z := z) (z' := z') h cells p U g c [] E he
  rw [List.append_nil] at hh
  exact congrArg Prod.fst hh

end QAEncoder.Trace.Packed
