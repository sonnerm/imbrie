import imbrie.PWLoad
import imbrie.RUDefs
import imbrie.PWRun
import imbrie.PWRunErr
import imbrie.RPRun

/-! # RU · T3′–T6′ for a run over a pass from any start (frozen and proved, `RU_workorder.md`)

Everything is stated for `R : RP.GRunW P L pass` with the laws of the pass (`RP.PassLaws`) and
`GInv` at the first state `R.st 0`; there is no `ginit`, no `P.a 0 = 1`, no `1 ≤ rq` (none of
`Valid`, `Small`, `Compat` reads `rq`). The clock of step `j` is `(R.st 0).st.k + j`
(`RP.GRunW.clock`); every schedule quantity (`P.Dprev`, `P.δk`, `weakTerm`, hence `P.a`,
`P.ashell`) is read at that clock, never at the step index.

* §1 state level (verdict (i)): `shellInv_state` (T3′(b)) and `error_state` (T4′(b)) from `GInv`
  of one state.
* §2 the run: `GRunW.ginv`, `GRunW.clock'`, `U_eq`, `coarsen`; T3′ `GRunW.shellInv'`, T4′
  `GRunW.error'`.
* §3 the frame (verdict (ii)): `frame_weak_start` (a `frameProduct` of bounded interval generators
  after a start frame with `FrameExp`), T5′ `GRunW.weak'`, T6′ `GRunW.stages'`.

For `R = GRun.toW`, `(R.st 0).st.U = 1`, `FrameExp 1 λ 0`, clock `0`: the
run-level bounds at clock `j` are recovered (with `hβ` over the run's clocks). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace PX.RU

open MBL Matrix ImbrieModel PX.PW PX.RP

variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-! ## §1 State level -/

/-- **T3′(b) at one state** (verdict (i)): the shell inventory of a state with `GInv`, at the
state's own clock. -/
theorem shellInv_state (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) {Y : GState L} (hG : GInv P ω o Y) (y : Fin L) (p : ℕ) :
    ∑ x ∈ (Weak.accSet P Y.st).filter (fun x => (Y.st.ord.entry x.1).anchor = y ∧
        Weak.tGrade P Y.st x.1 x.2 = p), Weak.tWeight P Y.st x.1 x.2 ≤
      Count.Psh (K.crowd P.cfac) p * P.Dprev Y.st.k ^ p := by
  have hX := hG.wf
  have hH := hG.hist
  set X := Y.st with hXdef
  set k := X.k with hk
  have hOk := Params.Compat.ok hP hK
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  have hcinv : Count.Cinvt K' ≤ P.Cinvt := Params.Compat.cinvt_crowd hOk hS hK
  have hC : 0 ≤ P.Cinvt := hK.cinvt_nonneg
  have hD0 : 0 ≤ P.Dprev k := Dprev_nonneg P k
  set S := skel P ω o K X hP hK hX.j0 hX.j2 hX.j3 hX.j4 with hSdef
  have hrec : ∀ y n, S.recInv y n ≤ ENNReal.ofReal (P.Dprev k) ^ n := by
    rw [hSdef, skel_recInv]
    exact (j10ord_iff P ω o hX.j0).1 hX.j10.ord
  have hpos : ∀ z j, S.posInv z j ≤ ENNReal.ofReal (P.Dprev k) ^ j := by
    intro z j
    have h := posInv_le_Npos P ω o (dropPend_j0 ω o hX.j0) (GHist.dropPend P ω o hX.j0 hH) z j
    have h2 : S.posInv z j ≤ ENNReal.ofReal (X.Npos z j) := by
      rw [hSdef, skel_posInv]; exact h
    have h3 := hX.j10.Npos z j
    rw [← ENNReal.ofReal_pow hD0]
    exact h2.trans (ENNReal.ofReal_le_ofReal h3)
  have hδ : ENNReal.ofReal (P.Dprev k) * S.δ ≤ ENNReal.ofReal (P.θc θ0) := by
    unfold Params.θc
    split_ifs with hkc
    · show ENNReal.ofReal (P.Dprev k) * (if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux) ≤ _
      simp only [hkc, ↓reduceIte, mul_zero, zero_le]
    · show ENNReal.ofReal (P.Dprev k) * (if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux) ≤ _
      rw [show (if P.kc = ⊤ then (0 : ENNReal) else ENNReal.ofReal P.δaux) =
        ENNReal.ofReal P.δaux by simp only [hkc, ↓reduceIte], ← ENNReal.ofReal_mul hD0]
      exact ENNReal.ofReal_le_ofReal (Params.Dprev_mul_δaux_le hP hS hC hkc k)
  have h1 := S.shellInv_le hOk (Params.θc_nonneg hS) (Params.θc_lt_one hS) hδ hrec hpos y p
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
    Params.Dpre_le_Dprev P K' hP hcinv k
  have hPsh0 : 0 ≤ Count.Psh K p := Count.Psh_nonneg K hOk p
  have hPsh : 0 ≤ Count.Psh K' p := by
    rw [hK', Count.Psh_crowd]
    exact mul_nonneg (by linarith [Params.one_le_c2_θc hS]) hPsh0
  have hPP : Count.Psh K' p ≤ Count.Psh (K.crowd P.cfac) p := by
    rw [hK', Count.Psh_crowd, Count.Psh_crowd]
    exact mul_le_mul_of_nonneg_right (Params.c2_θc_le_cfac hS) hPsh0
  have hR0 : 0 ≤ Count.Psh (K.crowd P.cfac) p * P.Dprev k ^ p :=
    mul_nonneg (hPsh.trans hPP) (pow_nonneg hD0 p)
  rw [← ENNReal.ofReal_le_ofReal_iff hR0, hL]
  refine h1.trans ?_
  rw [← ENNReal.ofReal_pow hD0, ← ENNReal.ofReal_mul hPsh]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPP (pow_nonneg hD0 p))

/-- **T4′(b) at one state** (verdict (i)): if every nonzero pending record has grade `≥ π`, the
off-diagonal part of the working Hamiltonian is at most `δ_k(L) + pendLoad L π` at the state's
clock `k`. -/
theorem error_state (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) {Y : GState L} (hG : GInv P ω o Y) (π : ℕ)
    (hπ : ∀ q, (Y.st.pend.entry q).op ≠ 0 → π ≤ (Y.st.pend.entry q).grade) :
    opNorm (PMLimit.offDiag (Y.st.work (boxHam P.γ ω o L))) ≤ P.δk L Y.st.k + pendLoad P L π := by
  have hX := hG.wf
  have hH := hG.hist
  set X := Y.st with hXdef
  have hq0 : 0 ≤ P.qstar := qstar_nonneg hP
  have hq1 : P.qstar < 1 := qstar_lt_one θ0 hS
  -- T3′(c) at the state
  have normInv : ∀ (y : Fin L) (p : ℕ) (s : Finset X.ord.idx),
      (∀ i ∈ s, (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p) →
      ∑ i ∈ s, ‖(X.ord.entry i).op‖ ≤ P.qstar ^ p := by
    intro y p s hs
    calc ∑ i ∈ s, ‖(X.ord.entry i).op‖
        ≤ ∑ i ∈ s, (X.ord.entry i).weight * P.Γ ^ p := by
          refine sum_le_sum fun i hi => ?_
          have := hX.j6.ord i
          rw [(hs i hi).2] at this
          exact this
      _ = P.Γ ^ p * ∑ i ∈ s, (X.ord.entry i).weight := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ P.Γ ^ p * P.Dprev X.k ^ p :=
          mul_le_mul_of_nonneg_left (hX.j10.ord y p s hs) (pow_nonneg (Params.Γ_nonneg hP) p)
      _ ≤ P.qstar ^ p := Params.Γ_Dprev_le θ0 K hP hS hK X.k p
  -- the ordinary ledger
  have h3 : ∑' i, ‖(X.ord.entry i).op‖ ≤ L * (P.qstar ^ P.a X.k / (1 - P.qstar)) := by
    refine hX.j9.sum_ord.tsum_le_of_sum_le fun s => ?_
    rw [← sum_fiberwise s (fun i => (X.ord.entry i).anchor)]
    calc ∑ y : Fin L, ∑ i ∈ s with (X.ord.entry i).anchor = y, ‖(X.ord.entry i).op‖
        ≤ ∑ _y : Fin L, P.qstar ^ P.a X.k / (1 - P.qstar) := by
          refine sum_le_sum fun y _ => ?_
          set s' := s.filter fun i => (X.ord.entry i).anchor = y
          rw [← sum_fiberwise_of_maps_to (g := fun i => (X.ord.entry i).grade)
            (t := s'.image fun i => (X.ord.entry i).grade)
            (fun i hi => mem_image_of_mem _ hi)]
          refine (sum_le_sum fun p _ => ?_).trans
            (PX.sum_pow_le_tail hq0 hq1 (P.a X.k) _ fun p hp => ?_)
          · refine normInv y p _ fun i hi => ?_
            rw [mem_filter] at hi
            exact ⟨(mem_filter.1 hi.1).2, hi.2⟩
          · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
            exact hX.j4.ord i
      _ = L * (P.qstar ^ P.a X.k / (1 - P.qstar)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the pending ledger
  have hCr : 0 ≤ P.Cres := by linarith [hP.Cres]
  have h4 : ∑' q, ‖(X.pend.entry q).op‖ ≤ L * (P.Cres * ∑' j : ℕ, loadTerm P (j + π)) := by
    refine hX.j9.sum_pend.tsum_le_of_sum_le fun s => ?_
    set s0 := s.filter fun q => (X.pend.entry q).op ≠ 0
    have hs0 : ∑ q ∈ s, ‖(X.pend.entry q).op‖ = ∑ q ∈ s0, ‖(X.pend.entry q).op‖ :=
      (sum_filter_of_ne fun q _ hq => norm_ne_zero_iff.1 hq).symm
    rw [hs0, ← sum_fiberwise s0 (fun i => (X.pend.entry i).anchor)]
    calc ∑ y : Fin L, ∑ i ∈ s0 with (X.pend.entry i).anchor = y, ‖(X.pend.entry i).op‖
        ≤ ∑ _y : Fin L, P.Cres * ∑' j : ℕ, loadTerm P (j + π) := by
          refine sum_le_sum fun y _ => ?_
          set s' := s0.filter fun i => (X.pend.entry i).anchor = y
          rw [← sum_fiberwise_of_maps_to (g := fun i => (X.pend.entry i).grade)
            (t := s'.image fun i => (X.pend.entry i).grade)
            (fun i hi => mem_image_of_mem _ hi)]
          calc _ ≤ ∑ p ∈ s'.image fun i => (X.pend.entry i).grade, P.Cres * loadTerm P p := by
                refine sum_le_sum fun p _ => ?_
                have := PX.PW.pendInv θ0 K hP hS hK hX hH y p
                  (s'.filter fun i => (X.pend.entry i).grade = p) fun i hi => by
                  rw [mem_filter] at hi
                  exact ⟨(mem_filter.1 hi.1).2, hi.2⟩
                exact this.trans_eq (by rw [loadTerm, mul_assoc])
            _ = P.Cres * ∑ p ∈ s'.image fun i => (X.pend.entry i).grade, loadTerm P p := by
                rw [mul_sum]
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left (RunErr.sum_le_tail
                  (fun p => ?_) (loadTerm_summable θ0 hP hS) π _ fun p hp => ?_) hCr
                · exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg p)) 5)
                    (pow_nonneg hq0 p)
                · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
                  exact hπ i (mem_filter.1 (mem_filter.1 hi).1).2
      _ = L * (P.Cres * ∑' j : ℕ, loadTerm P (j + π)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- replay and assembly
  have hD : X.D.IsDiag := by
    intro s t hst
    unfold State.D
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun j _ => hX.j9.diag j hst
  have h1 : opNorm (PMLimit.offDiag (X.work (boxHam P.γ ω o L))) ≤
      2 * opNorm (∑' i, (X.ord.entry i).op + ∑' q, (X.pend.entry q).op) :=
    PMControls.error_of_replay hD ((show _ = _ from hX.j9.replay).trans (add_assoc _ _ _))
  refine h1.trans ?_
  rw [MFI.opNorm_eq]
  have h2 := norm_tsum_le_tsum_norm hX.j9.sum_ord
  have h2' := norm_tsum_le_tsum_norm hX.j9.sum_pend
  have h5 := norm_add_le (∑' i, (X.ord.entry i).op) (∑' q, (X.pend.entry q).op)
  unfold Params.δk pendLoad
  have e1 : 2 * (L * (P.qstar ^ P.a X.k / (1 - P.qstar))) =
      2 * L * P.qstar ^ P.a X.k / (1 - P.qstar) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
  have e2 : 2 * (L * (P.Cres * ∑' j : ℕ, loadTerm P (j + π))) =
      2 * L * P.Cres * ∑' j : ℕ, loadTerm P (j + π) := by
    rw [← mul_assoc, ← mul_assoc]
  linarith

/-! ## §2 The run -/

section Run
variable {pass : Pass L} (R : GRunW P L pass) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hL : PassLaws P ω o pass)
  (h0 : GInv P ω o (R.st 0))

include hP hS hK hω hL h0 in
/-- `GInv` at every step (`RP.GRunW.inv`). -/
theorem GRunW.ginv (j : ℕ) : GInv P ω o (R.st j) :=
  R.inv θ0 hP hS hK.cinvt_nonneg hω hL h0 j

include hL in
/-- The clock of step `j` (`RP.GRunW.clock` with the clock law of the pass). -/
theorem GRunW.clock' (j : ℕ) : (R.st j).st.k = (R.st 0).st.k + j :=
  R.clock hL.clock j

include hL in
/-- **The frame of a run from a start**: the clock unitaries in front of the start's frame. -/
theorem U_eq (j : ℕ) :
    (R.st j).st.U = BoundedMBL.frameProduct (fun i => clockU P (R.st i).st) j * (R.st 0).st.U := by
  induction j with
  | zero => show _ = 1 * _; rw [one_mul]
  | succ j ih =>
    rw [R.next j]
    show (pass (R.st j)).st.U = clockU P (R.st j).st * BoundedMBL.frameProduct _ j * _
    rw [hL.U, mul_assoc, ← ih]
    rfl

/-- The cells of a state are carried into cells of the next state ((S1) of the step, and the pass
splits no cell: `hcell`, a law not in `RP.PassLaws`; for `gpassZ` the partition is unchanged,
`gpassZ_cell` below). -/
theorem coarsen (hcell : ∀ (Y : GState L) (c : Fin Y.st.part.n),
      ∃ c'' : Fin (pass Y).inter.st.part.n, Y.st.part.cell c ⊆ (pass Y).inter.st.part.cell c'')
    (j : ℕ) (c : Fin (R.st j).st.part.n) :
    ∃ c' : Fin (R.st (j + 1)).st.part.n,
      (R.st j).st.part.cell c ⊆ (R.st (j + 1)).st.part.cell c' := by
  obtain ⟨c'', hc''⟩ := hcell (R.st j) c
  have h := (R.gated j).strong.coarsen c''
  have e := R.next j
  revert h
  generalize R.st (j + 1) = Y at e ⊢
  subst e
  rintro ⟨c', hc'⟩
  exact ⟨c', hc''.trans hc'⟩

/-- `gpassZ` splits no cell (its partition is the state's). -/
theorem gpassZ_cell (P : Params) (Y : GState L) (c : Fin Y.st.part.n) :
    ∃ c'' : Fin (gpassZ P Y).inter.st.part.n,
      Y.st.part.cell c ⊆ (gpassZ P Y).inter.st.part.cell c'' :=
  ⟨c, subset_rfl⟩

include hP hS hK hω hL h0 in
/-- **T3′(b) along a run from a start** (verdict (i)). -/
theorem GRunW.shellInv' (j : ℕ) (y : Fin L) (p : ℕ) :
    ∑ x ∈ (Weak.accSet P (R.st j).st).filter (fun x => ((R.st j).st.ord.entry x.1).anchor = y ∧
        Weak.tGrade P (R.st j).st x.1 x.2 = p), Weak.tWeight P (R.st j).st x.1 x.2 ≤
      Count.Psh (K.crowd P.cfac) p * P.Dprev ((R.st 0).st.k + j) ^ p := by
  rw [← GRunW.clock' R hL j]
  exact shellInv_state θ0 K hP hS hK (GRunW.ginv R θ0 K hP hS hK hω hL h0 j) y p

include hP hS hK hω hL h0 in
/-- **T4′(b) along a run from a start** (verdict (i)): error `δ_{k₀+j}(L) + pendLoad L π_j`. -/
theorem GRunW.error' (π : ℕ → ℕ)
    (hπ : ∀ j q, ((R.st j).st.pend.entry q).op ≠ 0 → π j ≤ ((R.st j).st.pend.entry q).grade)
    (j : ℕ) :
    opNorm (PMLimit.offDiag ((R.st j).st.work (boxHam P.γ ω o L))) ≤
      P.δk L ((R.st 0).st.k + j) + pendLoad P L (π j) := by
  rw [← GRunW.clock' R hL j]
  exact error_state θ0 K hP hS hK (GRunW.ginv R θ0 K hP hS hK hω hL h0 j) (π j) (hπ j)

end Run

/-! ## §3 The frame (verdict (ii)) -/

/-- **Weak locality of a product of bounded interval generators after a start frame.** As
`Local.frame_weak`, with `U₀` on the right and its cost `ℓ₀` in the budget: the site tails of
`frameProduct U K * U₀` come from `frameProduct_expansion` (rate `λ → λ − 2Σℓ`) followed by
`FrameExp U₀` (rate `→ λ − 2Σℓ − 2ℓ₀ ≥ λ − 2β`), then `ObservableExpansion.lbit_tail`,
`BHInverse.inverse_tail`, `Local.weak_fwd_of_tails`, `Local.weak_inv_of_tails`. Same constants as
`Local.frame_weak`. -/
theorem frame_weak_start {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → BoundedMBL.Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ) (ℓ : ℕ → ℝ) (K : ℕ)
    (U₀ : unitaryGroup (Config L) ℂ) {lam β ℓ₀ : ℝ} (hF : FrameExp U₀ lam ℓ₀)
    (hβ : 2 * β < lam) (hsum : ℓ₀ + ∑ j ∈ Finset.range K, ℓ j ≤ β)
    (ints : ∀ j < K, (A j).Intervals) (hℓ : ∀ j < K, 0 ≤ ℓ j)
    (bounds : ∀ j < K, (A j).Bounded lam (ℓ j))
    (frame : ∀ j < K, (U j : Op L) = exp (A j).total)
    (skew : ∀ j < K, star (A j).total = -(A j).total) :
    Local.WeakFwd (BoundedMBL.frameProduct U K * U₀)
        (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2) (lam - 2 * β) ∧
      Local.WeakInv (BoundedMBL.frameProduct U K * U₀)
        (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2) (lam - 2 * β) := by
  obtain ⟨hℓ0, hFx⟩ := hF
  have hS0 : 0 ≤ ∑ j ∈ Finset.range K, ℓ j :=
    sum_nonneg fun j hj => hℓ j (mem_range.1 hj)
  have hν : 0 < lam - 2 * β := by linarith
  set V := BoundedMBL.frameProduct U K * U₀ with hV
  have fwd : Local.SiteTails V (2 * Real.exp lam) (lam - 2 * β) := by
    intro i a r
    have supp : MFI.SupportedOn (ball i 0) (siteOp i (pauli a)) := by
      intro k hk Q
      apply Anderson.siteOp_commute _ Q (pauli a)
      rintro rfl
      simp only [ball, Finset.mem_filter, Finset.mem_univ, Nat.add_zero, le_refl, and_self,
        not_true_eq_false] at hk
    have zb : ball i 0 = {i} := by
      ext j
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_zero,
        Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (le_antisymm h.2 h.1), fun eq => by subst j; exact ⟨le_rfl, le_rfl⟩⟩
    have hx := BoundedMBL.Interaction.observableExpansion_ball i 0 supp lam
    have h1 := BoundedMBL.frameProduct_expansion A U ℓ K hx ints hℓ bounds frame skew
      (by linarith)
    have h2 := hFx i _ _ _ (by linarith) (by linarith) h1
    have h3 := h2.weaken (show lam - 2 * β ≤ lam - 2 * ∑ j ∈ Finset.range K, ℓ j - 2 * ℓ₀ by
      linarith)
    have e : star (U₀ : Op L) * (star (BoundedMBL.frameProduct U K : Op L) * siteOp i (pauli a) *
        (BoundedMBL.frameProduct U K : Op L)) * (U₀ : Op L) = lbit V i a := by
      show _ = star ((BoundedMBL.frameProduct U K : Op L) * (U₀ : Op L)) * siteOp i (pauli a) *
        ((BoundedMBL.frameProduct U K : Op L) * (U₀ : Op L))
      rw [star_mul]; simp only [mul_assoc]
    rw [e] at h3
    have t := BoundedMBL.Interaction.ObservableExpansion.lbit_tail h3 hν r
    rw [zb, Finset.card_singleton, Nat.cast_one, mul_one] at t
    refine t.trans ?_
    calc _ ≤ 2 * Real.exp (-(lam - 2 * β) * r) * (Real.exp lam * 1) := by
          gcongr; exact Anderson.norm_siteOp_pauli_le i a
      _ = _ := by rw [mul_one, mul_assoc, mul_comm (Real.exp _), ← mul_assoc]
  have inv : Local.SiteTails (star V)
      (8 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β)))) (lam - 2 * β) := by
    intro i a r
    have := ImbrieModel.BHInverse.inverse_tail (star V) (c := 2 * Real.exp lam)
      (b := lam - 2 * β) (mul_nonneg (show (0 : ℝ) ≤ 2 from Nat.cast_nonneg 2) (Real.exp_pos _).le)
      hν (by rw [star_star]; exact fwd) i a r
    refine this.trans (le_of_eq ?_)
    rw [← mul_assoc 4, show (4 : ℝ) * 2 = 8 from by exact_mod_cast (rfl : 4 * 2 = 8)]
  have hq : 0 < 1 - Real.exp (-(lam - 2 * β)) := by
    have := Real.exp_lt_one_iff.mpr (show -(lam - 2 * β) < 0 by linarith); linarith
  have hq1 : 1 - Real.exp (-(lam - 2 * β)) ≤ 1 := by
    have := Real.exp_pos (-(lam - 2 * β)); linarith
  have he := Real.exp_pos lam
  refine ⟨Local.weak_fwd_of_tails _
      (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 8 from Nat.cast_nonneg 8) he.le) hq.le) hν
      inv (le_of_eq ?_),
    Local.weak_inv_of_tails _
      (mul_nonneg (show (0 : ℝ) ≤ 2 from Nat.cast_nonneg 2) he.le) hν fwd ?_⟩
  · rw [← mul_div_assoc, div_div, ← sq, ← mul_assoc,
      show (4 : ℝ) * 8 = 32 from by exact_mod_cast (rfl : 4 * 8 = 32)]
  · rw [div_le_div_iff₀ hq (sq_pos_of_pos hq)]
    have hq2 : (1 - Real.exp (-(lam - 2 * β))) ^ 2 ≤ 1 - Real.exp (-(lam - 2 * β)) := by
      rw [sq]; exact mul_le_of_le_one_right hq.le hq1
    have h42 : 0 ≤ 4 * (2 * Real.exp lam) :=
      mul_nonneg (Nat.cast_nonneg 4) (mul_nonneg (Nat.cast_nonneg 2) he.le)
    calc 4 * (2 * Real.exp lam) * (1 - Real.exp (-(lam - 2 * β))) ^ 2
        ≤ 4 * (2 * Real.exp lam) * (1 - Real.exp (-(lam - 2 * β))) :=
          mul_le_mul_of_nonneg_left hq2 h42
      _ ≤ 32 * Real.exp lam * (1 - Real.exp (-(lam - 2 * β))) := by linarith [mul_pos he hq]

section RunFrame
variable {pass : Pass L} (R : GRunW P L pass) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hL : PassLaws P ω o pass)
  (h0 : GInv P ω o (R.st 0))
include hP hS hK hω hL h0

/-- **T5′ along a run from a start** (verdict (ii)): weak locality with the start's frame cost
`ℓ₀` (`FrameExp`) in the budget and the series read at the run's clocks `k₀ + j`. -/
theorem GRunW.weak' {lam β ℓ₀ : ℝ} (hF : FrameExp (R.st 0).st.U lam ℓ₀)
    (hs1 : ∀ j, Summable fun p => weakTerm P K lam ((R.st 0).st.k + j) p)
    (hs2 : Summable fun j => ∑' p, weakTerm P K lam ((R.st 0).st.k + j) p)
    (hβ : ℓ₀ + ∑' j, ∑' p, weakTerm P K lam ((R.st 0).st.k + j) p ≤ β)
    (hloc : 2 * β < lam) (j : ℕ) :
    Local.WeakFwd (R.st j).st.U (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2)
        (lam - 2 * β) ∧
      Local.WeakInv (R.st j).st.U (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2)
        (lam - 2 * β) := by
  set c := (R.st 0).st.k with hc
  have hG := GRunW.ginv R θ0 K hP hS hK hω hL h0
  have hℓ0 : ∀ i, 0 ≤ ∑' p, weakTerm P K lam (c + i) p :=
    fun i => tsum_nonneg fun p => weakTerm_nonneg hP K hK lam (c + i) p
  have hlam : 0 ≤ lam := by
    have : 0 ≤ ∑' i, ∑' p, weakTerm P K lam (c + i) p := tsum_nonneg hℓ0
    linarith [hF.1]
  have hsum : ℓ₀ + ∑ i ∈ range j, ∑' p, weakTerm P K lam (c + i) p ≤ β := by
    have := hs2.sum_le_tsum (range j) fun i _ => hℓ0 i
    linarith
  rw [U_eq R hL j]
  exact frame_weak_start
    (fun i => clockInter (R.st i).st hP (hG i).wf)
    (fun i => clockU P (R.st i).st) (fun i => ∑' p, weakTerm P K lam (c + i) p) j _ hF hloc hsum
    (fun i _ x _ a ha b hb z hz =>
      accIx_interval (hG i).wf x a b z ha hb (mem_Icc.1 hz).1 (mem_Icc.1 hz).2)
    (fun i _ => hℓ0 i)
    (fun i _ => RunAux.bounded_state θ0 K hP hS hK _ (hG i).wf (c + i) (GRunW.clock' R hL i)
      (fun y p => by
        rw [← GRunW.clock' R hL i]
        exact shellInv_state θ0 K hP hS hK (hG i) y p) hlam (hs1 i))
    (fun i _ => by rw [clockInter_total]; rfl)
    (fun i _ => by rw [clockInter_total]; exact Weak.gen_skew P (R.st i).st)

/-- **T6′ along a run from a start** (verdict (ii)): stage outputs with error
`δ_{k₀+j}(L) + pendLoad L π_j`, frame `(R.st j).st.U`, parts of the state, coarsening. -/
theorem GRunW.stages' {lam β ℓ₀ : ℝ}
    (hcell : ∀ (Y : GState L) (c : Fin Y.st.part.n),
      ∃ c'' : Fin (pass Y).inter.st.part.n, Y.st.part.cell c ⊆ (pass Y).inter.st.part.cell c'')
    (π : ℕ → ℕ)
    (hπ : ∀ j q, ((R.st j).st.pend.entry q).op ≠ 0 → π j ≤ ((R.st j).st.pend.entry q).grade)
    (hF : FrameExp (R.st 0).st.U lam ℓ₀)
    (hs1 : ∀ j, Summable fun p => weakTerm P K lam ((R.st 0).st.k + j) p)
    (hs2 : Summable fun j => ∑' p, weakTerm P K lam ((R.st 0).st.k + j) p)
    (hβ : ℓ₀ + ∑' j, ∑' p, weakTerm P K lam ((R.st 0).st.k + j) p ≤ β)
    (hloc : 2 * β < lam) :
    ∃ st : ∀ j, PMLimit.StageOutputs (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2)
        (lam - 2 * β) (boxHam P.γ ω o L) (P.δk L ((R.st 0).st.k + j) + pendLoad P L (π j)),
      (∀ j, (st j).U = (R.st j).st.U ∧
        (st j).parts = (R.st j).st.part.parts (R.st j).st.gate) ∧
      PMLimit.Coarsening st := by
  have hG := GRunW.ginv R θ0 K hP hS hK hω hL h0
  have hloc' : 0 < lam - 2 * β := by linarith
  have hq : 0 < 1 - Real.exp (-(lam - 2 * β)) := by
    have := Real.exp_lt_one_iff.mpr (show -(lam - 2 * β) < 0 by linarith); linarith
  have hℓ0 : ∀ i, 0 ≤ ∑' p, weakTerm P K lam ((R.st 0).st.k + i) p :=
    fun i => tsum_nonneg fun p => weakTerm_nonneg hP K hK lam _ p
  have hlam : 0 ≤ lam := by
    have : 0 ≤ ∑' i, ∑' p, weakTerm P K lam ((R.st 0).st.k + i) p := tsum_nonneg hℓ0
    linarith [hF.1]
  have hW := fun j => GRunW.weak' R θ0 K hP hS hK hω hL h0 hF hs1 hs2 hβ hloc j
  have herr := fun j => GRunW.error' R θ0 K hP hS hK hω hL h0 π hπ j
  refine ⟨fun j =>
    { two_le_Kw := by
        have hq1 : 1 - Real.exp (-(lam - 2 * β)) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
        have hq2 : (1 - Real.exp (-(lam - 2 * β))) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_right hq.le hq1).trans hq1
        have he : 1 ≤ Real.exp lam := Real.one_le_exp hlam
        rw [le_div_iff₀ (sq_pos_of_pos hq)]
        linarith
      μ_pos := hloc'
      U := (R.st j).st.U
      parts := (R.st j).st.part.parts (R.st j).st.gate
      supported := (R.st j).st.part.parts_supported _ (hG j).wf.j1.gate
      interval := (R.st j).st.part.parts_interval _
      pairwise := (R.st j).st.part.parts_pairwise _
      cover := (R.st j).st.part.parts_cover _
      nonempty := (R.st j).st.part.parts_nonempty _
      error := by
        have := herr j
        rw [State.work, State.frame] at this
        exact this
      weak_fwd := (hW j).1
      weak_inv := (hW j).2 }, fun j => ⟨rfl, rfl⟩, ?_⟩
  intro j x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨c', hc'⟩ := coarsen R hcell j c
  exact ⟨((R.st (j + 1)).st.part.cell c', (R.st (j + 1)).st.gate c'),
    List.mem_ofFn.2 ⟨c', rfl⟩, hc'⟩

end RunFrame

end PX.RU
