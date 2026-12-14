import imbrie.QPKeys
import imbrie.QPFacts

/-! # QPCBox · package CBOX: the context bound and (C-box) along the run

Round QA, wave 2, package **CBOX**. Log: `QP_CBOX_log.md`.

Discharges the two open hypotheses on the size of the boxes of the run:

* the context bound (RS 1.2 (X8): "`|I_g| ≤ C_inv a_k` by (U) and (R1) of 1.1") — `ctxAll`;
* the box-length bound ((C-box), `|Q_g| ≤ C_seed a_k`) — `boxLen`.

Both are proved for **every** selected record (the residual `R_g ≠ 0` of `CtxBound` is not used).

The argument (RS (X8), 3.a.3), on the actual run at step `j` (PX clock `k = j + 1`, `a = a_{j+1}`):

1. *The booking in the quotient.* `Σ_g` is a booking (an order-convex set of partition cells, (J2));
   its hull `I(Σ_g) = ivOf (phys Σ_g)` lies in `Λ`, and every site of it lies in a partition cell of
   `Σ_g`. By the coherence `PCoh` of the partition with the stored cells (`RInv.part`), each
   partition cell is the clip of one stored cell or a free site, so the stored-cell quotient sees at
   most `|Σ_g|` cells in `I(Σ_g)` (`qcount_book_le`). (J3): `|Σ_g| ≤ s p_g`, `s = 3`; the selection:
   `p_g < a_{k+1} ≤ q_+ a_k`.
2. *The collar.* `PP.qcount_preimage`: the full preimage of the quotient collar of radius `12 a`
   has exactly `24 a` more cells; it is a union of cells (`PP.unionOfCells_preimage`).
3. *(U)* (`PP.A3_U`, the register before `Strong_k`, `WFReg par j`): a union of `d` cells has length
   `≤ (4/3)(d + G a/q_-)`. Hence `|I_g| ≤ (4/3)(3q_+ + 24 + G/q_-) a` (`ctx_run`), which is
   `≤ C_inv a` under **(R1)** `(4/3)(3q_+ + 24 + G/q_-) ≤ C_inv` (RS 1.1, with `D_inv = 3q_+ + 24`).
4. *The box.* `|Q_g| ≤ |I_g| + 2(h_{k−1} + 1)` (the clip only shrinks), and the reach is geometric,
   `(q_- − 1) h_{k−1} ≤ (C_inv + K_cmp + 3) a` (`reach_le_par`, as `QPKeys.reach_le`). So
   `|Q_g| ≤ (C_inv + 2(C_inv + K_cmp + 3)/(q_- − 1) + 2) a ≤ C_seed a` under (C-box) in the form
   `C_inv + 2(C_inv + K_cmp + 3)/(q_- − 1) + 2 ≤ C_seed`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP

namespace QPCBox

/-! ## §1 The booking in the stored-cell quotient -/

section Count
variable {L : ℕ}

theorem cellOf_mono (Q : Partition L) {s t : Fin L} (h : s ≤ t) : Q.cellOf s ≤ Q.cellOf t := by
  by_contra hc
  exact absurd (Q.cell_lt (not_le.1 hc) (Q.mem_cellOf t) (Q.mem_cellOf s)) (not_lt.2 h)

/-- A site of a partition cell has the stored-cell index of the left end of that cell. -/
theorem cellIdx_eq {X : State L} {R : PP.Reg} (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hp : PCoh X R) (c : Fin X.part.n) {x : ℤ} (h1 : (RT.pIv X.part c).lo ≤ x)
    (h2 : x ≤ (RT.pIv X.part c).hi) :
    PP.cellIdx R.cells x = PP.cellIdx R.cells (RT.pIv X.part c).lo := by
  have hle := (RT.pIv X.part c).le
  rw [PP.A0.cellIdx_eq_iff hd]
  cases hpart : X.isPart c
  · obtain ⟨i, hcell, -⟩ := hp.free c hpart
    have hs := RT.pIv_of_single X.part c i hcell
    left
    omega
  · obtain ⟨d, hd', hcell⟩ := hp.stored c hpart
    have hs := RT.pIv_of_clip X.part c d hcell
    right
    exact ⟨d, hd', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **The hull of a booking meets at most `|Σ|` cells of the stored-cell quotient** (the partition
is coherent with the stored cells). -/
theorem qcount_book_le {X : State L} {R : PP.Reg}
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh X R)
    {B : Finset (Fin X.part.n)} (hB : X.part.IsBooking B) :
    PP.qcount R.cells (ivOf (X.part.phys B)) ≤ B.card := by
  obtain ⟨c0, hc0⟩ := hB.1
  obtain ⟨y0, hy0⟩ := X.part.cell_nonempty c0
  have hne : (X.part.phys B).Nonempty :=
    ⟨y0, X.part.mem_phys.2 (by rw [X.part.cellOf_eq hy0]; exact hc0)⟩
  have hlo : (ivOf (X.part.phys B)).lo = (((X.part.phys B).min' hne).val : ℤ) := by
    unfold ivOf; simp only [hne, ↓reduceDIte]
  have hhi : (ivOf (X.part.phys B)).hi = (((X.part.phys B).max' hne).val : ℤ) := by
    unfold ivOf; simp only [hne, ↓reduceDIte]
  unfold PP.qcount
  rw [PP.qcountZ_eq_card _ hd]
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := B) (f := fun c => PP.cellIdx R.cells (RT.pIv X.part c).lo))
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_Icc, hlo, hhi] at hx
  have hM := ((X.part.phys B).max' hne).isLt
  have h0 : 0 ≤ x := by omega
  have h1 : x ≤ (L : ℤ) - 1 := by omega
  have hsv := RT.site_val h0 h1
  have hms : (X.part.phys B).min' hne ≤ RT.site x h0 h1 := Fin.le_def.2 (by omega)
  have hsM : RT.site x h0 h1 ≤ (X.part.phys B).max' hne := Fin.le_def.2 (by omega)
  have hcm : X.part.cellOf ((X.part.phys B).min' hne) ∈ B :=
    X.part.mem_phys.1 (Finset.min'_mem _ _)
  have hcM : X.part.cellOf ((X.part.phys B).max' hne) ∈ B :=
    X.part.mem_phys.1 (Finset.max'_mem _ _)
  have hcs : X.part.cellOf (RT.site x h0 h1) ∈ B :=
    hB.2 _ _ _ hcm hcM (cellOf_mono _ hms) (cellOf_mono _ hsM)
  have hin := (RT.mem_pIv_iff X.part (X.part.cellOf (RT.site x h0 h1)) h0 h1).2
    (X.part.mem_cellOf _)
  exact Finset.mem_image.2 ⟨_, hcs, (cellIdx_eq hd hp _ hin.1 hin.2).symm⟩

end Count

/-! ## §2 The context: the collar and (U) -/

/-- **The length of the context** `I_g` of a record with a booking, on a register with `WF` before
`Strong_k` and a coherent partition: `|I_g| ≤ (4/3)(|Σ_g| + 24 a + G a_k/q_-)` (`a = P.a X.k`,
`a_k = par.a (k+1)`). -/
theorem ctx_len_le (P : Params) (par : PP.RegParams) (k : ℕ) {L : ℕ} {X : State L} {R : PP.Reg}
    (hWF : PP.WFReg par k R) (hp : PCoh X R) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book) :
    ((ctxG P R X i).len : ℝ) ≤ 4 / 3 * (((X.ord.entry i).book.card : ℝ) + 24 * (P.a X.k : ℝ) +
      par.G * par.a (k + 1) / par.qm) := by
  have hd := hWF.cells_disjoint
  have hU := PP.A3_U par k R hWF (ctxG P R X i)
    (PP.unionOfCells_preimage R.cells hd (ivOf (X.part.phys (X.ord.entry i).book))
      (12 * P.a X.k)).1
  have hq : PP.qcount R.cells (ctxG P R X i) =
      PP.qcount R.cells (ivOf (X.part.phys (X.ord.entry i).book)) + 2 * (12 * P.a X.k) :=
    PP.qcount_preimage R.cells hd _ _
  have hb := qcount_book_le hd hp hB
  have hqR : (PP.qcount R.cells (ctxG P R X i) : ℝ) ≤
      ((X.ord.entry i).book.card : ℝ) + 24 * (P.a X.k : ℝ) := by
    have hqN : PP.qcount R.cells (ctxG P R X i) ≤ (X.ord.entry i).book.card + 24 * P.a X.k := by
      omega
    exact_mod_cast hqN
  linarith only [hU, hqR]

/-! ## §3 Along the run -/

section Run
variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **The context bound along the run** (every selected record, every unit sample):
`|I_g| ≤ (4/3)(3q_+ + 24 + G/q_-) a_{j+1}`. -/
theorem ctx_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) (j : ℕ) (i : (F.runAt γ ω L j).1.st.ord.idx)
    (hi : i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st) :
    ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
      4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) * (F.P γ).a (j + 1) := by
  obtain ⟨hG, hR, hW⟩ := QPFacts.run_inv h hu L j
  have hk : (F.runAt γ ω L j).1.st.k = j + 1 := QPKeys.clock F γ ω L j
  have hB := (hG.wf.j2.ord i).2.2
  have hc := hG.wf.j3.ord i
  have hs : (F.Pr γ ω).s = 3 := h.sched.s
  have hsel : i ∈ Weak.selSet (F.Pr γ ω) (F.runAt γ ω L j).1.st := by
    have hi' := hi
    unfold Weak.sel at hi'
    split_ifs at hi' with hf
    · exact hf.mem_toFinset.1 hi'
    · exact absurd hi' (Finset.notMem_empty i)
  have hgr := hsel.2
  have hlen := ctx_len_le (F.Pr γ ω) F.par j hW hR.part i hB
  rw [hk] at hlen hgr
  have ha : (F.Pr γ ω).a (j + 1) = F.par.a (j + 1) := h.sched.a _
  have hb : (F.Pr γ ω).b (j + 1) = F.par.a (j + 1 + 1) := h.sched.a _
  have hPa : (F.P γ).a (j + 1) = F.par.a (j + 1) := h.sched.a _
  rw [hs] at hc
  rw [hb] at hgr
  rw [ha] at hlen
  rw [hPa]
  have hratio := F.par.hi_ratio (j + 1)
  have hgR : (((F.runAt γ ω L j).1.st.ord.entry i).grade : ℝ) ≤ F.par.a (j + 1 + 1) := by
    exact_mod_cast hgr.le
  have hcR : (((F.runAt γ ω L j).1.st.ord.entry i).book.card : ℝ) ≤
      3 * (((F.runAt γ ω L j).1.st.ord.entry i).grade : ℝ) := by exact_mod_cast hc
  have e : F.par.G * (F.par.a (j + 1) : ℝ) / F.par.qm =
      F.par.G / F.par.qm * (F.par.a (j + 1) : ℝ) := by ring
  rw [e] at hlen
  have hlin : 4 / 3 * (3 * (F.par.qp * (F.par.a (j + 1) : ℝ)) + 24 * (F.par.a (j + 1) : ℝ) +
      F.par.G / F.par.qm * (F.par.a (j + 1) : ℝ)) =
      4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) * F.par.a (j + 1) := by ring
  linarith only [hlen, hcR, hgR, hratio, hlin]

/-- **The headline: the context bound for every selected record** (RS 1.2 (X8)) under **(R1)**:
`(4/3)(3q_+ + 24 + G/q_-) ≤ C_inv`. The statement is, word for word, the body of
`QXFinal.CtxAll F γ` (this file does not import `QXFinal`; `QPCBoxEx.ctxAll_fin` gives it as
`QXFinal.CtxAll`). `HardIn` is not used. -/
theorem ctxAll (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) :
    ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
      ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
        ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
          F.bp.Cinv * (F.P γ).a (j + 1) :=
  fun _ _ hu _ j i hi =>
    (ctx_run h hu j i hi).trans (mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg _))

end Run

/-! ## §4 The box -/

/-- The clipped box is at most the interval plus the two collars. -/
theorem boxOf_len_le (L : ℕ) (J : PP.Iv) (r : ℕ) : (boxOf 0 L J r).len ≤ J.len + 2 * r := by
  have hw := QPKeys.boxOf_width L J r
  have hJ := J.le
  unfold Birth.Geometry.Ival.hi at hw
  unfold Birth.Geometry.Ival.len PP.Iv.len
  omega

/-- `(q_- − 1) Σ_{i<k} a_i ≤ a_k` (`RegParams.lo_ratio`). -/
theorem sum_lt_le_par (par : PP.RegParams) (k : ℕ) :
    (par.qm - 1) * ∑ i ∈ Finset.range k, (par.a i : ℝ) ≤ par.a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := par.lo_ratio k
    linarith

/-- **The reach is geometric** (`QPKeys.reach_le` with the register's `q_-`):
`(q_- − 1)·h_{k−1} ≤ (C_inv + K_cmp + 3)·a_k`. -/
theorem reach_le_par (bp : BoxPar) (P : Params) (par : PP.RegParams) (hP : ∀ n, P.a n = par.a n)
    (k : ℕ) :
    (par.qm - 1) * (reach bp P k : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * par.a k := by
  have hq : 0 ≤ par.qm - 1 := sub_nonneg.mpr par.qm_gt.le
  have h1 : (reach bp P k : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) *
      ∑ i ∈ Finset.range k, (par.a i : ℝ) := by
    have hsub : Finset.Ico bp.k0 k ⊆ Finset.range k := fun _ hi =>
      Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
    have hnat : reach bp P k ≤ (bp.Cinv + bp.Kcmp + 3) * ∑ i ∈ Finset.range k, par.a i := by
      rw [reach, ← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ ?_
      calc ∑ i ∈ Finset.Ico bp.k0 k, P.a i
          = ∑ i ∈ Finset.Ico bp.k0 k, par.a i := Finset.sum_congr rfl fun i _ => hP i
        _ ≤ ∑ i ∈ Finset.range k, par.a i := Finset.sum_le_sum_of_subset hsub
    have hcast : (reach bp P k : ℝ) ≤
        (((bp.Cinv + bp.Kcmp + 3) * ∑ i ∈ Finset.range k, par.a i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_sum] using hcast
  have h2 := sum_lt_le_par par k
  have hc : (0 : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (par.qm - 1) * (reach bp P k : ℝ)
      ≤ (par.qm - 1) * (((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) *
          ∑ i ∈ Finset.range k, (par.a i : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hq
    _ = ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * ((par.qm - 1) * ∑ i ∈ Finset.range k, (par.a i : ℝ)) := by
        ring
    _ ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * par.a k := mul_le_mul_of_nonneg_left h2 hc

section Box
variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **(C-box) along the run, the field `BoxBound.len_le`**: under (R1) and
`C_inv + 2(C_inv + K_cmp + 3)/(q_- − 1) + 2 ≤ C_seed`, every selected record of step `j` has
`|Q_g| ≤ C_seed a_{j+1}`. (`HardIn` is not used.) -/
theorem boxLen (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) :
    ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
      ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
        (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len ≤
          Cseed * (F.P γ).a (j + 1) := by
  intro L ω hu _ j i hi
  have hctx := (ctx_run h hu j i hi).trans
    (mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg ((F.P γ).a (j + 1))))
  have hk : (F.runAt γ ω L j).1.st.k = j + 1 := QPKeys.clock F γ ω L j
  have hbox := boxOf_len_le L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i)
    (reach F.bp (F.Pr γ ω) (F.runAt γ ω L j).1.st.k + 1)
  rw [hk] at hbox
  have hboxR : ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
      ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) +
        2 * (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) + 2 := by
    have e : boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i =
        boxOf 0 L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i)
          (reach F.bp (F.Pr γ ω) (j + 1) + 1) := by
      unfold boxG; rw [hk]
    rw [e]
    have h1 : ((boxOf 0 L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i)
        (reach F.bp (F.Pr γ ω) (j + 1) + 1)).len : ℝ) ≤
        ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) +
          2 * ((reach F.bp (F.Pr γ ω) (j + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hbox
    rw [Nat.cast_add, Nat.cast_one] at h1
    linarith only [h1]
  have hPa : ∀ n, (F.Pr γ ω).a n = F.par.a n := fun n => h.sched.a n
  have hr := reach_le_par F.bp (F.Pr γ ω) F.par hPa (j + 1)
  have hq : 0 < F.par.qm - 1 := sub_pos.mpr F.par.qm_gt
  have hA : (F.P γ).a (j + 1) = F.par.a (j + 1) := h.sched.a _
  rw [hA] at hctx ⊢
  have ha1 : (1 : ℝ) ≤ F.par.a (j + 1) := by exact_mod_cast F.par.a_pos (j + 1)
  have hreach : (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) ≤
      ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) * F.par.a (j + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_comm]
    exact hr
  have hfin : ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
      (Cseed : ℝ) * F.par.a (j + 1) := by
    calc _ ≤ (F.bp.Cinv : ℝ) * F.par.a (j + 1) +
          2 * (((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) * F.par.a (j + 1)) +
          2 * F.par.a (j + 1) := by linarith only [hboxR, hctx, hreach, ha1]
      _ = ((F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2) *
          F.par.a (j + 1) := by ring
      _ ≤ (Cseed : ℝ) * F.par.a (j + 1) := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
  exact_mod_cast hfin

end Box

end QPCBox
