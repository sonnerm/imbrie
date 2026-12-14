import imbrie.PXCountRun
import imbrie.PXSkelOut
import imbrie.PXRunBasic
import imbrie.PXBridge

/-! # PXSkel · run level: clocks, registers, carry, the truncated skeleton run, (J10) at `n+1`

For a rule-neutral run `R : NRun` (and `Run` through `toNRun`):

* `NRun.clock`: `(R.st k).k = k`.
* `NRun.Npos_eq`: `ofReal N⁺(R.st k) = Σ_{i<k} Skel.promoted P (R.st i)` (equality), under (J0) at
  the clocks `i < k`; `NRun.Nres_le`: `ofReal N^R(R.st k) ≤ Σ_{i<k} Skel.resNew P (R.st i)`.
* `NRun.carry_le`: `Skel.recInv (R.st (k+1)) ≤ (skel … (R.st k) …).outInv` (hypotheses at `k` only).
* `NRun.skelUpTo n`: the `Count.Run` with the real skeleton at clocks `i ≤ n` and the empty pass
  after, from `WellFormed` and `Hist` at the clocks `i ≤ n`. All fields proved.
* `NRun.j10_succ`: (J10) at clock `n+1` from `WellFormed`, `Hist` at `i ≤ n` and (J0) at `n+1`
  (through `Count.Run.inventory` on `skelUpTo n`). -/

noncomputable section
open scoped Classical ENNReal
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ}

/-! ## Constants -/

/-- `Valid` and `Compat` give the standing bounds of the count. -/
theorem Params.Compat.ok {P : Params} {K : Count.Consts} (hP : P.Valid) (hK : P.Compat K) :
    K.Ok := by
  obtain ⟨hs, hC, hKs, hCr, hKe, -⟩ := hK
  have h3 := hP.three_le_s
  refine ⟨by omega, ?_, ?_, by rw [hKs]; exact hP.Ksh, by rw [hCr]; linarith [hP.Cres]⟩
  · have : (3 : ℝ) ≤ K.Cph := hC ▸ hP.Cph
    exact_mod_cast (show (1 : ℝ) ≤ K.Cph by linarith)
  · have h1 : (1 : ℝ) ≤ P.s := by exact_mod_cast (by omega : 1 ≤ P.s)
    have hsq : (1 : ℝ) ≤ (P.s : ℝ) ^ 2 := one_le_pow₀ h1
    have : (1 : ℝ) ≤ K.Ke := by rw [hKe]; unfold Params.Ke; linarith
    exact_mod_cast this

/-! ## The initial ledger -/

theorem recInv_init (P : Params) (ω : Disorder) (o : ℤ) (plus : MBL.Config L) (y : Fin L) (p : ℕ) :
    Skel.recInv (init P ω o L plus) y p ≤ 1 := by
  unfold Skel.recInv
  show (∑' i : Fin L, if i = y ∧ 1 = p then ENNReal.ofReal 1 else 0) ≤ 1
  rw [tsum_fintype]
  calc (∑ i : Fin L, if i = y ∧ 1 = p then ENNReal.ofReal 1 else 0)
      ≤ ∑ i : Fin L, if y = i then (1 : ℝ≥0∞) else 0 :=
        sum_le_sum fun i _ => by
          split_ifs with h1 h2 <;> first | exact absurd h1.1.symm h2 | simp
    _ = 1 := by rw [sum_ite_eq]; simp

/-! ## The empty pass -/

theorem empty_recInv (K : Count.Consts) (a b ash : ℕ) (hash : ash ≤ a) (y : Fin L) (p : ℕ) :
    (Count.Pass.empty (L := L) K a b ash hash).recInv y p = 0 := by
  have : IsEmpty (Count.Pass.empty (L := L) K a b ash hash).Rec := inferInstanceAs (IsEmpty Empty)
  unfold Count.Pass.recInv; exact tsum_empty

theorem empty_posInv (K : Count.Consts) (a b ash : ℕ) (hash : ash ≤ a) (y : Fin L) (p : ℕ) :
    (Count.Pass.empty (L := L) K a b ash hash).posInv y p = 0 := by
  have : IsEmpty (Count.Pass.empty (L := L) K a b ash hash).Pos := inferInstanceAs (IsEmpty Empty)
  unfold Count.Pass.posInv; exact Fintype.sum_empty _

namespace NRun

variable {P : Params} {ω : Disorder} {o : ℤ} (R : NRun P ω o L)

theorem clock (k : ℕ) : (R.st k).k = k := by
  induction k with
  | zero => rw [R.init]; rfl
  | succ k ih =>
    rw [R.next]
    show (R.st k).k + 1 = k + 1
    rw [ih]

theorem Npos_succ (k : ℕ) : (R.st (k + 1)).Npos = (Weak.out P (R.st k)).st.Npos := by
  rw [R.next]; rfl

theorem Nres_succ (k : ℕ) : (R.st (k + 1)).Nres = (Weak.out P (R.st k)).st.Nres := by
  rw [R.next]; rfl

/-- **`N⁺` is the sum of the promotions of the earlier clocks** (W11, (S5)). -/
theorem Npos_eq (k : ℕ) (h0 : ∀ i < k, J0 ω o (R.st i)) (y : Fin L) (p : ℕ) :
    0 ≤ (R.st k).Npos y p ∧
      ENNReal.ofReal ((R.st k).Npos y p) = ∑ i ∈ range k, Skel.promoted P (R.st i) y p := by
  induction k with
  | zero =>
    rw [R.init]
    exact ⟨le_rfl, by simp [PX.init]⟩
  | succ k ih =>
    obtain ⟨hN, hE⟩ := ih fun i hi => h0 i (by omega)
    have hk := h0 k (by omega)
    rw [Npos_succ]
    refine ⟨?_, ?_⟩
    · show 0 ≤ (R.st k).Npos y p + ∑ i ∈ (Weak.short P (R.st k)).filter
        (fun i => ((R.st k).ord.entry i).anchor = y ∧ ((R.st k).ord.entry i).grade = p),
          ((R.st k).ord.entry i).weight
      exact add_nonneg hN (sum_nonneg fun i _ => (hk.ord i).2.2.le)
    · rw [inter_Npos P ω o (R.gradedFinite k) hk y p hN, hE, sum_range_succ]

/-- **`N^R` is at most the sum of the skeleton's residuals of the earlier clocks.** -/
theorem Nres_le (hP : P.Valid) (k : ℕ) (h0 : ∀ i < k, J0 ω o (R.st i)) (y : Fin L) (p : ℕ) :
    0 ≤ (R.st k).Nres y p ∧
      ENNReal.ofReal ((R.st k).Nres y p) ≤ ∑ i ∈ range k, Skel.resNew P (R.st i) y p := by
  induction k with
  | zero =>
    rw [R.init]
    exact ⟨le_rfl, by simp [PX.init]⟩
  | succ k ih =>
    obtain ⟨hN, hE⟩ := ih fun i hi => h0 i (by omega)
    have hk := h0 k (by omega)
    rw [Nres_succ]
    refine ⟨?_, ?_⟩
    · show 0 ≤ (R.st k).Nres y p + ∑ i ∈ (Weak.seeds P (R.st k)).filter
        (fun i => ((R.st k).ord.entry i).anchor = y ∧ ((R.st k).ord.entry i).grade = p),
          Weak.Rweight P (R.st k) i
      exact add_nonneg hN (sum_nonneg fun i _ => (WeakA.Rweight_pos P ω o hP hk i).le)
    · refine (inter_Nres_le P ω o hP (R.gradedFinite k) hk y p hN).trans ?_
      rw [sum_range_succ]
      gcongr

/-- **6.28 at one clock**: the ledger at `k+1` is dominated by the skeleton's `outInv` at `k`.
Hypotheses only at clock `k`. -/
theorem carry_le (K : Count.Consts) (hP : P.Valid) (hK : P.Compat K) (k : ℕ)
    (h0 : J0 ω o (R.st k)) (h2 : J2 (R.st k)) (h3 : J3 P (R.st k)) (h4 : J4 P (R.st k))
    (y : Fin L) (p : ℕ) :
    Skel.recInv (R.st (k + 1)) y p ≤ (skel P ω o K (R.st k) hP hK h0 h2 h3 h4).outInv y p := by
  rw [R.next, StrongData.recInv_out]
  exact out_recInv_le P ω o K hP hK h0 h2 h3 h4 (R.gradedFinite k) y p

/-! ## The truncated skeleton run -/

section UpTo
variable (K : Count.Consts) (hP : P.Valid) (hK : P.Compat K) (n : ℕ)
  (hwf : ∀ i ≤ n, WellFormed P ω o (R.st i))

/-- The skeleton at clock `i` if `i ≤ n`, the empty pass after. -/
def skelAt (i : ℕ) : Count.Pass (Fin L) K :=
  if h : i ≤ n then
    skel P ω o K (R.st i) hP hK (hwf i h).j0 (hwf i h).j2 (hwf i h).j3 (hwf i h).j4
  else Count.Pass.empty K (P.a i) (P.a (i + 1)) (P.ashell i) (Params.ashell_le_a hP i)

theorem skelAt_of_le {i : ℕ} (h : i ≤ n) : R.skelAt K hP hK n hwf i =
    skel P ω o K (R.st i) hP hK (hwf i h).j0 (hwf i h).j2 (hwf i h).j3 (hwf i h).j4 := by
  simp [skelAt, h]

theorem skelAt_of_gt {i : ℕ} (h : ¬ i ≤ n) : R.skelAt K hP hK n hwf i =
    Count.Pass.empty K (P.a i) (P.a (i + 1)) (P.ashell i) (Params.ashell_le_a hP i) := by
  simp [skelAt, h]

theorem skelAt_a (i : ℕ) : (R.skelAt K hP hK n hwf i).a = P.a i := by
  by_cases h : i ≤ n
  · rw [R.skelAt_of_le K hP hK n hwf h]; show P.a (R.st i).k = _; rw [R.clock]
  · rw [R.skelAt_of_gt K hP hK n hwf h]; rfl

theorem skelAt_b (i : ℕ) : (R.skelAt K hP hK n hwf i).b = P.a (i + 1) := by
  by_cases h : i ≤ n
  · rw [R.skelAt_of_le K hP hK n hwf h]; show P.a ((R.st i).k + 1) = _; rw [R.clock]
  · rw [R.skelAt_of_gt K hP hK n hwf h]; rfl

theorem skelAt_ash (i : ℕ) : (R.skelAt K hP hK n hwf i).ashell = P.ashell i := by
  by_cases h : i ≤ n
  · rw [R.skelAt_of_le K hP hK n hwf h]; show P.ashell (R.st i).k = _; rw [R.clock]
  · rw [R.skelAt_of_gt K hP hK n hwf h]; rfl

theorem skelAt_δ_le (i : ℕ) :
    (R.skelAt K hP hK n hwf i).δ ≤ if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux := by
  by_cases h : i ≤ n
  · rw [R.skelAt_of_le K hP hK n hwf h]; exact le_rfl
  · rw [R.skelAt_of_gt K hP hK n hwf h]; exact bot_le

theorem skelAt_promoted {i : ℕ} (h : i ≤ n) :
    (R.skelAt K hP hK n hwf i).promoted = Skel.promoted P (R.st i) := by
  rw [R.skelAt_of_le K hP hK n hwf h, skel_promoted]

theorem skelAt_resNew {i : ℕ} (h : i ≤ n) :
    (R.skelAt K hP hK n hwf i).resNew = Skel.resNew P (R.st i) := by
  rw [R.skelAt_of_le K hP hK n hwf h, skel_resNew]

/-- **The skeleton run truncated after clock `n`.** Real passes at `i ≤ n` (from `WellFormed` at
`i ≤ n`), empty passes after. `init` (Def. 2.4), `carry` (`carry_le` for `k+1 ≤ n`; the empty
ledger after), `posReg` (`Hist.posReg` + `Npos_eq` at `k ≤ n`; empty after). -/
def skelUpTo (hH : ∀ i ≤ n, Hist P ω o (R.st i)) : Count.Run (Fin L) K where
  a := P.a
  ash := P.ashell
  X := R.skelAt K hP hK n hwf
  floor_a := R.skelAt_a K hP hK n hwf
  floor_b := R.skelAt_b K hP hK n hwf
  floor_sh := R.skelAt_ash K hP hK n hwf
  init y p := by
    rw [R.skelAt_of_le K hP hK n hwf (Nat.zero_le n), skel_recInv, R.init]
    exact recInv_init P ω o R.plus y p
  carry k y p := by
    by_cases h : k + 1 ≤ n
    · rw [R.skelAt_of_le K hP hK n hwf h, R.skelAt_of_le K hP hK n hwf (by omega : k ≤ n),
        skel_recInv]
      exact R.carry_le K hP hK k _ _ _ _ y p
    · rw [R.skelAt_of_gt K hP hK n hwf h, empty_recInv]; exact bot_le
  posReg k z j := by
    by_cases h : k ≤ n
    · rw [R.skelAt_of_le K hP hK n hwf h, skel_posInv]
      refine (posInv_le_Npos P ω o (hwf k h).j0 (hH k h) z j).trans (le_of_eq ?_)
      rw [(R.Npos_eq k (fun i hi => (hwf i (by omega)).j0) z j).2]
      refine sum_congr rfl fun i hi => ?_
      rw [R.skelAt_promoted K hP hK n hwf (by have := mem_range.1 hi; omega)]
    · rw [R.skelAt_of_gt K hP hK n hwf h, empty_posInv]; exact bot_le

theorem skelUpTo_X {hH : ∀ i ≤ n, Hist P ω o (R.st i)} {i : ℕ} (h : i ≤ n) :
    (R.skelUpTo K hP hK n hwf hH).X i =
      skel P ω o K (R.st i) hP hK (hwf i h).j0 (hwf i h).j2 (hwf i h).j3 (hwf i h).j4 :=
  R.skelAt_of_le K hP hK n hwf h

end UpTo

/-- The crowded reserve of the truncated skeleton run: `D_k δ_k ≤ θ_c` at every clock
(0 = 0 without crowding; (C-aux) with). Input of `Count.Run.inventory`. -/
theorem skelUpTo_δ (K : Count.Consts) (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K)
    (n : ℕ) (hwf : ∀ i ≤ n, WellFormed P ω o (R.st i)) (hH : ∀ i ≤ n, Hist P ω o (R.st i))
    (k : ℕ) :
    ENNReal.ofReal (Count.Dpre (K.crowd (Count.c2 (P.θc θ0))) (R.skelUpTo K hP hK n hwf hH).ash k) *
      ((R.skelUpTo K hP hK n hwf hH).X k).δ ≤ ENNReal.ofReal (P.θc θ0) := by
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  have hOk := Params.Compat.ok hP hK
  have hcinv : Count.Cinvt K' ≤ P.Cinvt := Params.Compat.cinvt_crowd hOk hS hK
  have h15 : (0 : ℝ) ≤ Count.Cinvt K' := by
    unfold Count.Cinvt; exact le_trans (by norm_num) (le_max_left _ _)
  have hC : 0 ≤ P.Cinvt := h15.trans hcinv
  refine (mul_le_mul_of_nonneg_left (R.skelAt_δ_le K hP hK n hwf k) bot_le).trans ?_
  unfold Params.θc
  split_ifs with hkc
  · simp
  · have hD0 : 0 ≤ Count.Dpre K' P.ashell k := (Real.exp_pos _).le
    show ENNReal.ofReal (Count.Dpre K' P.ashell k) * ENNReal.ofReal P.δaux ≤ _
    rw [← ENNReal.ofReal_mul hD0]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (Params.Dpre_le_Dprev P K' hP hcinv k) hP.δaux_pos.le).trans
      (Params.Dprev_mul_δaux_le hP hS hC hkc k))

/-- **(J10) at clock `n+1`**: from `WellFormed` and `Hist` at the clocks `≤ n` and (J0) at `n+1`,
by `Count.Run.inventory` on `skelUpTo n` (6.26 for the ledger, 6.27 for the registers) and
`Dpre ≤ Dprev` (C1 in the form `Count.Cinvt K ≤ P.Cinvt`). -/
theorem j10_succ (K : Count.Consts) (θ0 : ℝ) (hP : P.Valid) (ha0 : P.a 0 = 1) (hS : P.Small θ0)
    (hK : P.Compat K)
    (n : ℕ) (hwf : ∀ i ≤ n, WellFormed P ω o (R.st i)) (hH : ∀ i ≤ n, Hist P ω o (R.st i))
    (h0' : J0 ω o (R.st (n + 1))) : J10 P (R.st (n + 1)) := by
  set CR := R.skelUpTo K hP hK n hwf hH with hCR
  have hOk := Params.Compat.ok hP hK
  have hs : Count.Schedule CR.a CR.ash := hP.schedule ha0
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  have hcinv : Count.Cinvt K' ≤ P.Cinvt := Params.Compat.cinvt_crowd hOk hS hK
  have h15 : (0 : ℝ) ≤ Count.Cinvt K' := by
    unfold Count.Cinvt; exact le_trans (by norm_num) (le_max_left _ _)
  have hC : 0 ≤ P.Cinvt := h15.trans hcinv
  have hDk : ∀ k, Count.Dpre K' P.ashell k ≤ P.Dprev k := fun k =>
    Params.Dpre_le_Dprev P K' hP hcinv k
  have hδ := R.skelUpTo_δ K θ0 hP hS hK n hwf hH
  have hD : Count.Dpre K' P.ashell (n + 1) ≤ P.Dprev (n + 1) := hDk (n + 1)
  have hD0 : 0 ≤ Count.Dpre K' P.ashell (n + 1) := (Real.exp_pos _).le
  have hpow : ∀ p : ℕ, ENNReal.ofReal (Count.Dpre K' P.ashell (n + 1)) ^ p ≤
      ENNReal.ofReal (P.Dprev (n + 1) ^ p) := fun p => by
    rw [← ENNReal.ofReal_pow hD0]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hD0 hD p)
  have hDp : ∀ p : ℕ, 0 ≤ P.Dprev (n + 1) ^ p := fun p => pow_nonneg (Dprev_nonneg P _) p
  obtain ⟨-, -, -, hout, -, -, -⟩ :=
    CR.inventory hOk hs (Params.θc_nonneg hS) (Params.θc_lt_one hS) hδ n
  obtain ⟨-, -, -, -, -, hN1, hR1⟩ :=
    CR.inventory hOk hs (Params.θc_nonneg hS) (Params.θc_lt_one hS) hδ (n + 1)
  have hclk : (R.st (n + 1)).k = n + 1 := R.clock (n + 1)
  have h0s : ∀ i < n + 1, J0 ω o (R.st i) := fun i hi => (hwf i (by omega)).j0
  refine ⟨?_, fun y p => ?_, fun y p => ?_⟩
  · refine (j10ord_iff P ω o h0').2 fun y p => ?_
    rw [hclk, ← ENNReal.ofReal_pow (Dprev_nonneg P _)]
    have hc := R.carry_le K hP hK n (hwf n le_rfl).j0 (hwf n le_rfl).j2 (hwf n le_rfl).j3
      (hwf n le_rfl).j4 y p
    have ho := hout y p
    rw [hCR, R.skelUpTo_X K hP hK n hwf le_rfl] at ho
    exact hc.trans (ho.trans (hpow p))
  · rw [hclk]
    have hE := (R.Npos_eq (n + 1) h0s y p).2
    have hN := hN1 y p
    have hsum : CR.Nplus (n + 1) y p = ∑ i ∈ range (n + 1), Skel.promoted P (R.st i) y p :=
      sum_congr rfl fun i hi => by
        rw [hCR]
        show (R.skelAt K hP hK n hwf i).promoted y p = _
        rw [R.skelAt_promoted K hP hK n hwf (by have := mem_range.1 hi; omega)]
    rw [hsum, ← hE] at hN
    exact (ENNReal.ofReal_le_ofReal_iff (hDp p)).1 (hN.trans (hpow p))
  · rw [hclk]
    have hE := (R.Nres_le hP (n + 1) h0s y p).2
    have hN := hR1 y p
    have hsum : CR.NR (n + 1) y p = ∑ i ∈ range (n + 1), Skel.resNew P (R.st i) y p :=
      sum_congr rfl fun i hi => by
        rw [hCR]
        show (R.skelAt K hP hK n hwf i).resNew y p = _
        rw [R.skelAt_resNew K hP hK n hwf (by have := mem_range.1 hi; omega)]
    rw [hsum] at hN
    have hC : 0 ≤ P.Cres * (1 + (p : ℝ)) ^ 5 := by have := hP.Cres; positivity
    have hfin : ENNReal.ofReal ((R.st (n + 1)).Nres y p) ≤
        ENNReal.ofReal (P.Cres * (1 + (p : ℝ)) ^ 5 * P.Dprev (n + 1) ^ p) := by
      refine hE.trans (hN.trans ?_)
      rw [ENNReal.ofReal_mul hC, hK.2.2.2.1]
      gcongr
      exact hpow p
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (hDp p))).1 hfin

end NRun

/-! ## The same for `Run` (forced births) -/

namespace Run

variable {P : Params} {ω : Disorder} {o : ℤ} (R : Run P ω o L)

theorem clock (k : ℕ) : (R.st k).k = k := R.toNRun.clock k

end Run

end PX
