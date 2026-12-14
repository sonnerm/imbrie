import imbrie.PXRunWF

/-! # PX · T3 along a run: shells (6.14) and norms of the ledger

The frozen statements of the work order (section "Run level"), each with the one added
hypothesis `hflag : ∀ k, FlagOk (R.step k)` that `Run.wellFormed'` needs (`Run` has no flag
clause; `strong_j1` is false without it).

* `Run.shellInv` (T3(b)): from the skeleton run `skelUpTo k` (`Count.Run.inventory`, third part)
  and the dictionary `skel_sgrade`, `skel_sweight`; `Dpre ≤ Dprev`.
* `Run.normInv` (T3(c)): (J6) and (J10).ord at clock `k`, `D_{k-1} ≤ D_* = exp(C_invt Λ)`. -/

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ}

theorem Params.Γ_nonneg (hP : P.Valid) : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _

theorem Params.Dprev_le_star (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) (k : ℕ) : P.Dprev k ≤ Real.exp (P.Cinvt * P.Λ) :=
  Params.Dprev_le_exp P hP hS.Λ_summable hK.cinvt_nonneg k

/-- `Γ^p D_{k-1}^p ≤ q_*^p`. -/
theorem Params.Γ_Dprev_le (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) (k p : ℕ) : P.Γ ^ p * P.Dprev k ^ p ≤ P.qstar ^ p := by
  rw [Params.qstar, mul_pow, mul_comm (P.Γ ^ p)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Dprev_nonneg P k) (Params.Dprev_le_star θ0 K hP hS hK k) p)
    (pow_nonneg (Params.Γ_nonneg hP) p)

section RunLevel
variable {L : ℕ} (R : Run P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (ha0 : P.a 0 = 1)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hflag : ∀ k, FlagOk (R.step k))
include hP ha0 hS hK hω hflag

theorem Run.wf (k : ℕ) : WellFormed P ω o (R.st k) :=
  (R.wellFormed' θ0 K hP ha0 hS hK hω hflag k).1

theorem Run.hist (k : ℕ) : Hist P ω o (R.st k) :=
  (R.wellFormed' θ0 K hP ha0 hS hK hω hflag k).2

/-- **T3(b), shells (6.14; amendment 3.3.1)**: the accepted shells of clock `k` with anchor `y`
and grade `p` weigh at most `P_shᶜ(p) D_{k-1}^p`, `P_shᶜ = P_sh` with `K_sh ↦ cfac K_sh`
(`cfac = 1` without crowding). -/
theorem Run.shellInv (k : ℕ) (y : Fin L) (p : ℕ) :
    ∑ x ∈ (Weak.accSet P (R.st k)).filter (fun x => ((R.st k).ord.entry x.1).anchor = y ∧
        Weak.tGrade P (R.st k) x.1 x.2 = p), Weak.tWeight P (R.st k) x.1 x.2 ≤
      Count.Psh (K.crowd P.cfac) p * P.Dprev k ^ p := by
  have hwf : ∀ i ≤ k, WellFormed P ω o (R.st i) := fun i _ => R.wf θ0 K hP ha0 hS hK hω hflag i
  have hH : ∀ i ≤ k, Hist P ω o (R.st i) := fun i _ => R.hist θ0 K hP ha0 hS hK hω hflag i
  set X := R.st k with hXdef
  have hX := hwf k le_rfl
  set CR := R.toNRun.skelUpTo K hP hK k hwf hH with hCR
  have hOk := Params.Compat.ok hP hK
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  obtain ⟨-, -, hsh, -⟩ := CR.inventory hOk (hP.schedule ha0) (Params.θc_nonneg hS)
    (Params.θc_lt_one hS) (R.toNRun.skelUpTo_δ K θ0 hP hS hK k hwf hH) k
  have e : CR.X k = skel P ω o K (R.toNRun.st k) hP hK (hwf k le_rfl).j0 (hwf k le_rfl).j2
      (hwf k le_rfl).j3 (hwf k le_rfl).j4 := R.toNRun.skelUpTo_X K hP hK k hwf (hH := hH) le_rfl
  have h1 := (congrArg (fun S : Count.Pass (Fin L) K => S.shellInv y p) e).symm.trans_le (hsh y p)
  set S := skel P ω o K (R.toNRun.st k) hP hK (hwf k le_rfl).j0 (hwf k le_rfl).j2
    (hwf k le_rfl).j3 (hwf k le_rfl).j4 with hSdef
  have hw : ∀ x ∈ (Weak.accSet P X).filter (fun x => (X.ord.entry x.1).anchor = y ∧
      Weak.tGrade P X x.1 x.2 = p), 0 ≤ Weak.tWeight P X x.1 x.2 :=
    fun x _ => (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le
  have hL : ENNReal.ofReal (∑ x ∈ (Weak.accSet P X).filter (fun x => (X.ord.entry x.1).anchor = y ∧
      Weak.tGrade P X x.1 x.2 = p), Weak.tWeight P X x.1 x.2) = S.shellInv y p := by
    rw [ENNReal.ofReal_sum_of_nonneg hw, sum_filter, ← sum_coe_sort (Weak.accSet P X)]
    unfold Count.Pass.shellInv
    refine sum_congr rfl fun t _ => ?_
    have e1 : S.sgrade t = Weak.tGrade P X t.1.1 t.1.2 := skel_sgrade P ω o K hP hK _ _ _ _ t
    have e2 : S.sweight t = ENNReal.ofReal (Weak.tWeight P X t.1.1 t.1.2) :=
      skel_sweight P ω o K hP hK _ _ _ _ t
    rw [e1, e2]
    have e3 : S.sanchor t = (X.ord.entry t.1.1).anchor := rfl
    simp only [e3]
  have hD : Count.Dpre K' P.ashell k ≤ P.Dprev k :=
    Params.Dpre_le_Dprev P K' hP (Params.Compat.cinvt_crowd hOk hS hK) k
  have hD0 : 0 ≤ Count.Dpre K' P.ashell k := (Real.exp_pos _).le
  have hPsh0 : 0 ≤ Count.Psh K p := Count.Psh_nonneg K hOk p
  have hPsh : 0 ≤ Count.Psh K' p := by
    rw [hK', Count.Psh_crowd]
    exact mul_nonneg (by linarith [Params.one_le_c2_θc hS]) hPsh0
  have hPP : Count.Psh K' p ≤ Count.Psh (K.crowd P.cfac) p := by
    rw [hK', Count.Psh_crowd, Count.Psh_crowd]
    exact mul_le_mul_of_nonneg_right (Params.c2_θc_le_cfac hS) hPsh0
  have hR0 : 0 ≤ Count.Psh (K.crowd P.cfac) p * P.Dprev k ^ p :=
    mul_nonneg (hPsh.trans hPP) (pow_nonneg (Dprev_nonneg P k) p)
  rw [← ENNReal.ofReal_le_ofReal_iff hR0, hL]
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (hPsh.trans hPP)]
  show ENNReal.ofReal (Count.Psh K' p) * ENNReal.ofReal (Count.Dpre K' P.ashell k) ^ p ≤ _
  rw [← ENNReal.ofReal_pow hD0]
  gcongr

/-- **T3(c), norms of the ledger**: the records of clock `k` with anchor `y` and grade `p` have
total norm at most `q_*^p`. -/
theorem Run.normInv (k : ℕ) (y : Fin L) (p : ℕ) (s : Finset (R.st k).ord.idx)
    (hs : ∀ i ∈ s, ((R.st k).ord.entry i).anchor = y ∧ ((R.st k).ord.entry i).grade = p) :
    ∑ i ∈ s, ‖((R.st k).ord.entry i).op‖ ≤ P.qstar ^ p := by
  have hX := R.wf θ0 K hP ha0 hS hK hω hflag k
  have hclk : (R.st k).k = k := R.clock k
  calc ∑ i ∈ s, ‖((R.st k).ord.entry i).op‖
      ≤ ∑ i ∈ s, ((R.st k).ord.entry i).weight * P.Γ ^ p := by
        refine sum_le_sum fun i hi => ?_
        have := hX.j6.ord i
        rw [(hs i hi).2] at this
        exact this
    _ = P.Γ ^ p * ∑ i ∈ s, ((R.st k).ord.entry i).weight := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ P.Γ ^ p * P.Dprev k ^ p := by
        have := hX.j10.ord y p s hs
        rw [hclk] at this
        exact mul_le_mul_of_nonneg_left this (pow_nonneg (Params.Γ_nonneg hP) p)
    _ ≤ P.qstar ^ p := Params.Γ_Dprev_le θ0 K hP hS hK k p

end RunLevel

end PX
