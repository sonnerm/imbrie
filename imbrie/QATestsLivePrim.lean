import imbrie.PXRunZero
import imbrie.QATestsLiveZero
import imbrie.QFEcSplit

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL PX

variable {L : ℕ}


variable {P : PX.Params} {X : State L} {π : I1WPass.Prim X} {lng : X.ord.idx → Prop}

/-- Nonzero shells need a nonzero principal and all of their connectors. -/
structure LivePrim (P : PX.Params) (X : State L) (π : I1WPass.Prim X) : Prop where
  gd : ∀ i, (X.ord.entry i).op = 0 → π.gd i = 0
  shell : ∀ i t, (X.ord.entry i).op = 0 → I1WPass.Ahat P X π i t = 0
  conn : ∀ i (t : ShellIx X.aIdx), ∀ z ∈ t.conns, (X.atom z).op = 0 → I1WPass.Ahat P X π i t = 0

theorem live_rule (P : PX.Params) (X : State L) :
    LivePrim P X (I1WPass.rulePrim P X) where
  gd := by
    intro i h
    change PX.pinch (X.ord.entry i).op = 0
    rw [h]
    ext a b
    simp only [PX.pinch, Matrix.zero_apply, Matrix.diagonal_zero]
  shell := by
    intro i t h
    unfold I1WPass.Ahat I1WPass.rulePrim
    simp only [PX.Zero.A_zero h, smul_zero]
  conn := by
    intro i t z hz h
    unfold I1WPass.Ahat I1WPass.rulePrim
    simp only [weakA_eq_zero_of_conn P X i hz h, smul_zero]

theorem zero_split (par' : I1FRun.Params) (X : State L) (R : PP.Reg) (gt : PP.Iv → ℝ × ℝ) :
    I1WTRun.splitT par' X R gt 0 = 0 := by
  unfold I1WTRun.splitT I1OpPhys.phys
  have hz (cl : List (I1FRun.Core L)) : I1TCover.TmapL par' cl 0 = 0 := by
    simpa only [sub_self] using QFEcSplit.TmapL_sub par' cl 0 0
  simp only [mul_zero, zero_mul, hz]

theorem live_prim (par' : I1FRun.Params) (P : PX.Params) (R : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : State L) : LivePrim P X (I1WTRun.compPrimT par' P R gt X) where
  gd := by
    intro i h
    rw [I1WTRun.compPrimT_gd,h,zero_split]
  shell := by
    intro i t h
    have hs : I1WPrim.shellS P (I1WPrim.coreUnits R gt) X i t = 0 := by
      unfold I1WPrim.shellS
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [PX.Zero.A_zero (P := P) (X := {X with plus := y}) (i := i) h,smul_zero]
    unfold I1WPass.Ahat I1WTRun.compPrimT
    simp only [hs,smul_zero]
  conn := fun i _ _ hz h => ahatT_eq_zero_of_conn par' P R gt X i hz h

def LiveShell {X : State L} (i : X.ord.idx) (t : ShellIx X.aIdx) : Prop :=
  (X.ord.entry i).op ≠ 0 ∧ ∀ z ∈ t.conns, (X.atom z).op ≠ 0

theorem nest_live (h : LivePrim P X π) {m : ℕ} {A : Op L} {f : Fin m → FC.AccIx P X π lng}
    {c : ℂ} (hn : c • FC.nest P X π lng A f ≠ 0) :
    A ≠ 0 ∧ ∀ i, LiveShell (X := X) (f i).1.1 (f i).1.2 := by
  have nh : FC.nest P X π lng A f ≠ 0 := by intro hz; apply hn; rw [hz,smul_zero]
  constructor
  · rintro rfl
    apply nh
    unfold FC.nest
    induction List.ofFn f with
    | nil => rfl
    | cons a l ih =>
      have hz : PX.comm (I1WPass.Ahat P X π a.1.1 a.1.2) 0 = 0 := by
        simp only [PX.comm, mul_zero, zero_mul, sub_self]
      rw [List.foldl_cons,hz,ih]
  intro i
  exact ⟨fun hz => nh (nest_eq_zero P X π lng A f i (h.shell _ _ hz)),
    fun z hm hz => nh (nest_eq_zero P X π lng A f i (h.conn _ _ z hm hz))⟩

end QATests
