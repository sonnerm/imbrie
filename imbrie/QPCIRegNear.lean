import imbrie.QPCIRegGeo
import imbrie.QPCIScRun
import imbrie.QPRaise

/-! # QPCIRegNear (package SCENE2): the anchor count `near` of `SceneHypR` at the run

Round QA (2026-12-07), package **SCENE2**. Log: `QP_SCENE2_log.md`.

At a failing test of stage `j + 1` (`a = a(j+1)`, `N = S_B ∩ Λ`, `J = J_B`, `n = |J|`):

* `cell_card_le`: every cell of the test state has at most `M = ⌊G a⌋` sites (a stored cell is the
  frozen guard of a core, (K2); `|S_P| ≤ G t_P` (K3); `t_P ≤ a_j ≤ a` (K5)).
* bookings: an ordinary record has `≤ s p` cells ((J3); `GState.inter` has no word seeds), a
  pending record's base has `≤ s(p − n_o) + 10 s n_o ≤ 10 s p` cells ((P3) + `RegBound`).
* hence the anchor of a grade-`p` record meeting `N` lies within `ℓ = 10 s p M` sites of `S_B`
  (the anchor and the meeting point lie in the physical interval of the booking, of `≤ 10 s p M`
  sites), and the sites within `ℓ` of `S_B` in `Λ` number at most `n + 2ℓ`, and at most `n` unless
  `J` is uncut on a side, where `n ≥ K_cmp a`.
* **`near_run`** (field `near`): `κ = κR F = 20 s G / K_cmp` (`s = 3`): `2ℓ ≤ κ p K_cmp a`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRaise

namespace QPCI.Reg

open QPCI.Sc

variable {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-! ## Elementary counting -/

/-- The number of sites of `Λ` in an integer interval. -/
theorem card_clip_le (L : ℕ) (I : PP.Iv) :
    ((clip L I).card : ℤ) ≤ max (min I.hi ((L : ℤ) - 1) + 1 - max I.lo 0) 0 := by
  have h : (clip L I).card ≤ (Finset.Icc (max I.lo 0) (min I.hi ((L : ℤ) - 1))).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ)) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, mem_clip] at hi
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hL : (i.val : ℤ) ≤ (L : ℤ) - 1 := by have := i.isLt; omega
      exact ⟨max_le hi.1 (by positivity), le_min hi.2 hL⟩
    · intro i _ i' _ hii
      simp only at hii
      exact Fin.ext (by exact_mod_cast hii)
  rw [Int.card_Icc] at h
  have h2 : (((min I.hi ((L : ℤ) - 1) + 1 - max I.lo 0).toNat : ℕ) : ℤ) ≤
      max (min I.hi ((L : ℤ) - 1) + 1 - max I.lo 0) 0 := by
    rw [Int.toNat_eq_max]
  exact (Nat.cast_le.2 h).trans h2

/-- Two sites of an interval are at most its cardinality apart. -/
theorem span_le {L : ℕ} {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {a b : Fin L}
    (ha : a ∈ S) (hb : b ∈ S) : b.val ≤ a.val + S.card := by
  rcases le_total a b with h | h
  · have hsub : Finset.Icc a b ⊆ S := fun z hz =>
      hS a b z ha hb (Finset.mem_Icc.1 hz).1 (Finset.mem_Icc.1 hz).2
    have := Finset.card_le_card hsub
    rw [Fin.card_Icc] at this
    omega
  · have : b.val ≤ a.val := h
    omega

/-- The physical sites of a booking: at most `|booking| · M` when every cell has `≤ M` sites. -/
theorem card_phys_le {L : ℕ} (Pt : Partition L) (M : ℕ) (hM : ∀ c, (Pt.cell c).card ≤ M)
    (bk : Finset (Fin Pt.n)) : (Pt.phys bk).card ≤ bk.card * M := by
  rw [Pt.card_phys]
  calc ∑ c ∈ bk, (Pt.cell c).card ≤ ∑ _c ∈ bk, M := Finset.sum_le_sum fun c _ => hM c
    _ = bk.card * M := by rw [Finset.sum_const, smul_eq_mul]

/-- **The anchor lies near `S`**: a point of an interval booking inside `[S.lo, S.hi]`, an anchor
in the booking, a booking of at most `ℓ / M` cells of `≤ M` sites. -/
theorem anchor_near {L : ℕ} (Pt : Partition L) (M ℓ : ℕ) (hM : ∀ c, (Pt.cell c).card ≤ M)
    (bk : Finset (Fin Pt.n)) (hbk : Pt.IsBooking bk) (hℓ : bk.card * M ≤ ℓ) (S : PP.Iv)
    (y : Fin L) (hy : y ∈ Pt.phys bk) (hm : (Pt.phys bk ∩ clip L S).Nonempty) :
    S.lo - ℓ ≤ (y.val : ℤ) ∧ (y.val : ℤ) ≤ S.hi + ℓ := by
  obtain ⟨x, hx⟩ := hm
  rw [Finset.mem_inter, mem_clip] at hx
  have hI := Pt.phys_interval hbk
  have h1 := span_le hI hx.1 hy
  have h2 := span_le hI hy hx.1
  have hc := (card_phys_le Pt M hM bk).trans hℓ
  have h1' : (y.val : ℤ) ≤ x.val + ℓ := by
    have : y.val ≤ x.val + ℓ := by omega
    exact_mod_cast this
  have h2' : (x.val : ℤ) ≤ y.val + ℓ := by
    have : x.val ≤ y.val + ℓ := by omega
    exact_mod_cast this
  omega

private theorem clip_near_case {L slo shi x r ℓ n c : ℤ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L - 1) (hxlo : slo ≤ x) (hxhi : x ≤ shi)
    (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ)
    (hc : c ≤ max (min (shi + ℓ) (L - 1) + 1 - max (slo - ℓ) 0) 0)
    (hn : n = max (slo - r) 0 + max (min (shi + r) (L - 1) - max (slo - r) 0) 0
      - max (slo - r) 0 + 1) :
    c ≤ n ∨ (c ≤ n + 2 * ℓ ∧ r ≤ n) := by
  have hloR : max (slo - r) 0 ≤ x := max_le (by linarith) hx0
  have hhiR : x ≤ min (shi + r) (L - 1) := le_min (by linarith) hxL
  have hloL : max (slo - ℓ) 0 ≤ x := max_le (by linarith) hx0
  have hhiL : x ≤ min (shi + ℓ) (L - 1) := le_min (by linarith) hxL
  have hn' : n = min (shi + r) (L - 1) - max (slo - r) 0 + 1 := by
    rw [max_eq_left (by linarith : 0 ≤ min (shi + r) (L - 1) - max (slo - r) 0)] at hn
    linarith
  have hc' : c ≤ min (shi + ℓ) (L - 1) + 1 - max (slo - ℓ) 0 := by
    rwa [max_eq_left (by linarith : 0 ≤ min (shi + ℓ) (L - 1) + 1 - max (slo - ℓ) 0)] at hc
  have hhi_add : min (shi + ℓ) (L - 1) ≤ min (shi + r) (L - 1) + ℓ := by
    rcases le_total (shi + r) (L - 1) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have hlo_sub : max (slo - r) 0 - ℓ ≤ max (slo - ℓ) 0 := by
    rcases le_total (slo - r) 0 with h | h
    · rw [max_eq_right h]; exact (by linarith : 0 - ℓ ≤ 0).trans (le_max_right _ _)
    · rw [max_eq_left h]; exact (by linarith : slo - r - ℓ ≤ slo - ℓ).trans (le_max_left _ _)
  have h2ℓ : c ≤ n + 2 * ℓ := by linarith
  by_cases h1 : shi + r ≤ L - 1
  · right
    rw [min_eq_left h1] at hn'
    exact ⟨h2ℓ, by linarith⟩
  · by_cases h2 : 0 ≤ slo - r
    · right
      rw [max_eq_left h2] at hn'
      exact ⟨h2ℓ, by linarith⟩
    · left
      rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)] at hn'
      have := min_le_right (shi + ℓ) (L - 1)
      have := le_max_right (slo - ℓ) 0
      linarith

/-! ## Cells and bookings at the test -/

theorem one_le_G (par : PP.RegParams) : 1 ≤ par.G := by
  have hG := par.G_ge
  have hq := PP.A5Constants.one_sub_inv_qm_pos par
  have hC0 := par.C0_eq
  have hD := PP.A5Constants.D0_pos par
  have hqp := PP.A5Constants.qp_pos par
  have hs : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
  have hC : 1 ≤ par.C0 := by rw [hC0, hs]; linarith
  have hinv : 0 < 1 / par.qm := div_pos one_pos (PP.A5Constants.qm_pos par)
  have hle : 2 * par.C0 ≤ 2 * par.C0 / (1 - 1 / par.qm) := by
    rw [le_div_iff₀ hq]
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  linarith

/-- **Cell length at the test**: every cell of the test state has at most `⌊G a(j+1)⌋` sites. -/
theorem cell_card_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (c : Fin (passZ F γ ω L j).st.part.n) :
    ((passZ F γ ω L j).st.part.cell c).card ≤ ⌊F.par.G * (F.par.a (j + 1) : ℝ)⌋₊ := by
  have hP := pcoh_passZ h hω L j
  have hWF := (QPFacts.run_inv h hω L j).2.2
  have hG1 := one_le_G F.par
  have ha1 : (1 : ℝ) ≤ F.par.a (j + 1) := by exact_mod_cast F.par.a_pos (j + 1)
  have haj : (F.par.a j : ℝ) ≤ F.par.a (j + 1) := by
    have h1 := F.par.lo_ratio j
    have h2 := F.par.qm_gt
    have h3 : (0 : ℝ) ≤ F.par.a j := Nat.cast_nonneg _
    have h4 : (1 : ℝ) * F.par.a j ≤ F.par.qm * F.par.a j := mul_le_mul_of_nonneg_right h2.le h3
    linarith
  apply Nat.le_floor
  by_cases hp : (passZ F γ ω L j).st.isPart c = true
  · obtain ⟨d, hdm, hcell⟩ := hP.stored c hp
    obtain ⟨Pc, hPc, hguard, -, -⟩ := hWF.k2.2 d hdm
    obtain ⟨-, hlen⟩ := hWF.k3 Pc hPc
    have htag : Pc.tag ≤ F.par.a j := hWF.k5 Pc hPc
    have hcard : ((clip L d).card : ℤ) ≤ (d.len : ℤ) := by
      have := card_clip_le L d
      have := d.le
      unfold PP.Iv.len
      omega
    rw [hcell]
    rw [hguard] at hlen
    have hc' : ((clip L d).card : ℝ) ≤ d.len := by exact_mod_cast hcard
    have ht' : (Pc.tag : ℝ) ≤ F.par.a j := by exact_mod_cast htag
    have hG0 := PP.A5Constants.G_pos F.par
    calc ((clip L d).card : ℝ) ≤ d.len := hc'
      _ ≤ F.par.G * Pc.tag := hlen
      _ ≤ F.par.G * F.par.a j := mul_le_mul_of_nonneg_left ht' hG0.le
      _ ≤ F.par.G * F.par.a (j + 1) := mul_le_mul_of_nonneg_left haj hG0.le
  · obtain ⟨i, hcell, -⟩ := hP.free c (by simpa using hp)
    rw [hcell, Finset.card_singleton, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hG1 ha1

/-- **The anchor-count constant** `κ = 20 s G / K_cmp` (`s = 3`). -/
def κR (F : QPRun.RuleFam) : ℝ := 20 * 3 * F.par.G / F.bp.Kcmp

theorem κR_nonneg (F : QPRun.RuleFam) : 0 ≤ κR F :=
  div_nonneg (mul_nonneg (by norm_num) (PP.A5Constants.G_pos F.par).le) (Nat.cast_nonneg _)

/-! ## The field `near` -/

/-- **Field `near`** of `SceneHypR` at `κ = κR F`: the anchors of grade-`p` records meeting
`S_B ∩ Λ` lie in a set of at most `n (1 + κ p)` sites. -/
theorem near_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) (hK : 0 < F.bp.Kcmp)
    {L : ℕ} {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg} (hat : AtTest F γ ω L j C B R1)
    (n : ℕ) (hnZ : (n : ℤ) = (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1) (p : ℕ) :
    ∃ Y : Finset (Fin L), (Y.card : ℝ) ≤ n * (1 + κR F * p) ∧
      (∀ i, MeetsO (passZ F γ ω L j) (NB F γ ω L j B) i →
        ((passZ F γ ω L j).st.ord.entry i).grade = p →
        ((passZ F γ ω L j).st.ord.entry i).anchor ∈ Y) ∧
      (∀ q, MeetsP (passZ F γ ω L j) (NB F γ ω L j B) q →
        ((passZ F γ ω L j).st.pend.entry q).grade = p →
        ((passZ F γ ω L j).st.pend.entry q).anchor ∈ Y) := by
  have hω := hat.1
  have hκ := κR_nonneg F
  have hI := QPCI.passZ_interWF h hω L j
  have hp := QPCI.passZ_pendInter h hω L j
  have hs3 : (F.Pr γ ω).s = 3 := h.sched.s
  set S := guardS F γ ω L j B with hSdef
  set M := ⌊F.par.G * (F.par.a (j + 1) : ℝ)⌋₊ with hMdef
  have hM := cell_card_le h hω L j
  by_cases hN : (NB F γ ω L j B).Nonempty
  swap
  · refine ⟨∅, ?_, fun i hi => absurd (hi.mono Finset.inter_subset_right) hN,
      fun q hq => absurd (hq.mono Finset.inter_subset_right) hN⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg hκ (Nat.cast_nonneg _)))
  obtain ⟨x0, hx0⟩ := hN
  have hx0S : S.lo ≤ (x0.val : ℤ) ∧ (x0.val : ℤ) ≤ S.hi := mem_clip.1 hx0
  have hx0L := x0.isLt
  set ℓ : ℕ := 10 * 3 * p * M with hℓ
  refine ⟨clip L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩, ?_, ?_, ?_⟩
  · -- the count
    set r : ℕ := F.bp.Kcmp * (F.P γ).a (j + 1) with hr
    have hc := card_clip_le L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩
    simp only at hc
    have hlo := QPKeys.boxOf_lo L S r
    have hhi := QPKeys.boxOf_hi L S r
    have hJ : (JB F γ ω L j B) = PX.RP.boxOf 0 L S r := rfl
    rw [hJ, hlo, hhi] at hnZ
    have hcase : ((clip L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩).card : ℤ) ≤ n ∨
        (((clip L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩).card : ℤ) ≤ n + 2 * ℓ ∧
          (r : ℤ) ≤ n) :=
      clip_near_case (Nat.cast_nonneg x0.val) (by omega) hx0S.1 hx0S.2
        (Nat.cast_nonneg r) (Nat.cast_nonneg ℓ) hc hnZ
    have hℓr : 2 * (ℓ : ℝ) ≤ κR F * p * r := by
      have hMle : (M : ℝ) ≤ F.par.G * F.par.a (j + 1) :=
        Nat.floor_le (mul_nonneg (PP.A5Constants.G_pos F.par).le (Nat.cast_nonneg _))
      have hae : ((F.P γ).a (j + 1) : ℝ) = F.par.a (j + 1) := by
        exact_mod_cast h.sched.a (j + 1)
      have hKr : (0 : ℝ) < F.bp.Kcmp := by exact_mod_cast hK
      have e : κR F * p * r = 60 * F.par.G * F.par.a (j + 1) * p := by
        rw [hr, Nat.cast_mul, hae, κR, mul_right_comm, ← mul_assoc, div_mul_cancel₀ _ hKr.ne',
          mul_right_comm, show (20 : ℝ) * 3 = 60 by norm_num, mul_right_comm (60 * F.par.G)]
      rw [e, hℓ]
      push_cast
      have hMp : (M : ℝ) * (60 * p) ≤ (F.par.G * F.par.a (j + 1)) * (60 * p) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hκp : 0 ≤ κR F * p := mul_nonneg hκ (Nat.cast_nonneg _)
    rcases hcase with h1 | ⟨h1, h2⟩
    · have h1' : ((clip L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩).card : ℝ) ≤ n := by
        exact_mod_cast h1
      have : 0 ≤ (n : ℝ) * (κR F * p) := mul_nonneg hn0 hκp
      linarith
    · have h1' : ((clip L ⟨S.lo - ℓ, S.hi + ℓ, by have := S.le; omega⟩).card : ℝ) ≤ n + 2 * ℓ := by
        exact_mod_cast h1
      have h2' : (r : ℝ) ≤ n := by exact_mod_cast h2
      linarith [mul_le_mul_of_nonneg_left h2' hκp]
  · intro i hi hgr
    rw [mem_clip]
    have hbk := (hI.j2.ord i).2.2
    have hc : ((passZ F γ ω L j).st.ord.entry i).book.card * M ≤ ℓ := by
      have h3 : ((passZ F γ ω L j).st.ord.entry i).book.card ≤
          (F.Pr γ ω).s * ((passZ F γ ω L j).st.ord.entry i).grade := hI.j3ord i rfl
      rw [hs3, hgr] at h3
      rw [hℓ]
      exact Nat.mul_le_mul_right M (h3.trans (by omega))
    exact anchor_near _ M ℓ hM _ hbk hc S _ (hI.j2.ord i).2.1 hi
  · intro q hq hgr
    rw [mem_clip]
    have hbk := (hI.j2.pend q).2.2.2
    have hy : ((passZ F γ ω L j).st.pend.entry q).anchor ∈
        (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base :=
      (passZ F γ ω L j).st.part.phys_mono (hI.j0.pend q).2.2.2 (hI.j2.pend q).2.1
    have hc : ((passZ F γ ω L j).st.pend.entry q).base.card * M ≤ ℓ := by
      have hreach := hp.p3.reach q
      have hreg := hp.reg ((passZ F γ ω L j).orig q)
      have hno := hp.p3.grade q
      change _ + (F.Pr γ ω).s * _ ≤ (F.Pr γ ω).s * _ at hreach
      change _ ≤ 10 * (F.Pr γ ω).s * _ at hreg
      rw [hs3] at hreach hreg
      rw [hgr] at hreach hno
      have hmeet : (((passZ F γ ω L j).st.pend.entry q).base ∩
          (passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card ≤
          ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hb : ((passZ F γ ω L j).st.pend.entry q).base.card ≤ 10 * 3 * p := by
        have e := Finset.card_sdiff_add_card_inter ((passZ F γ ω L j).st.pend.entry q).base
          ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I)
        have hreg' : ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card ≤
            10 * 3 * ((passZ F γ ω L j).ori q).n := hreg
        omega
      rw [hℓ]
      exact Nat.mul_le_mul_right M hb
    exact anchor_near _ M ℓ hM _ hbk hc S _ hy hq

end QPCI.Reg
