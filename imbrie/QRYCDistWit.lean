import imbrie.QRYCDistWitA
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef
import imbrie.QPPiv9bSafe

/-! # QRYCDistWit · Y1 leaf L5, piece (b): the choice (`freeWit`, `coreWit`)

Log: `QR_YC_log.md` §L5. New file. Pure part: `freeWit`, `coreWit` (a free site, resp. the least-clock live
candidate, with the three margins of `WitSpec`). The physical part at `geoIP` is `QRClsKP.witSpecR_F3g_P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace QRYCDist

open QPBXTCCert QPBXTCCertY QPBXTCCls QPGeoFz QPPiv9b

/-! ## 1. Pure choice -/

section Choice
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {G : QPBXTCCertP.DRGeoP} {c : QPT2Cat.T2Class}
  {cs : List PX.FH.BirthRec} {KA KB : ℝ} {tg : PX.FH.BirthRec → ℕ} {a sep : ℕ → ℕ} {h : QPT2Cat.KRow}

theorem birthOK_of (hG : GeoHyp c.hist h.t a sep) {Q : PX.FH.BirthRec} (hQ : Q ∈ c.hist) :
    BirthOK Q (a Q.k) := by
  have h1 := hG.BS Q hQ
  have h2 := hG.gl Q hQ
  have h3 := len_eq Q.S
  refine ⟨h1.1, h1.2, ?_⟩
  have : ((Q.S.len : ℕ) : ℤ) ≤ ((216 * a Q.k : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at this
  omega

theorem inQ_gS (hG : GeoHyp c.hist h.t a sep) {Q : PX.FH.BirthRec} (hQ : Q ∈ c.hist) {y : ℤ}
    (hy : InQ Q y) : y ∈ gS Q := by
  have h1 := hG.BS Q hQ
  simp only [gS, Finset.mem_Icc]
  exact ⟨h1.1.trans hy.1, hy.2.trans h1.2⟩

/-- **A free witness** (margins with `m = 0`). -/
theorem freeWit (s : Bool) (hG : GeoHyp c.hist h.t a sep) (htg : ∀ b, tg b = a b.k) (hKA : 216 ≤ KA)
    (hLam : ∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q)
    (hcs : ∀ Q ∈ c.hist, Q.k < h.t → ¬ Disjoint (gS Q) (act h) → Q ∈ cs)
    (hn : (act h).Nonempty) {y0 : ℤ} (hy0 : y0 ∈ Reg cs KA tg (endS h s)) (hf : FreeAt c h y0) :
    WitSpec F γ L G c cs KA KB tg h s (.free y0) := by
  have hKA0 : 0 ≤ KA := by linarith
  refine ⟨hf, hy0, ?_, ?_, ⟨{y0}, ?_, ?_⟩⟩
  · intro z hz
    simp only [tagW, Nat.cast_zero, mul_zero]
    obtain ⟨y, hya, hzR, -⟩ := s0_loc hG htg hKA hLam hcs (KA := KA) (tg := tg) hz
    by_cases hU : Reg cs KA tg y = Reg cs KA tg (endS h s)
    · exact ⟨z, hU ▸ hzR, by simp⟩
    · refine ⟨endS h s, mem_reg_self _, ?_⟩
      have := reg_side (cs := cs) (tg := tg) s hKA0 (endS_side s hn hya) hU hzR
      have e : ((endS h s - z : ℤ) : ℝ) = -((z - endS h s : ℤ) : ℝ) := by push_cast; ring
      rw [e, mul_neg]
      linarith
  · intro x hx
    simp only [SiteOf] at hx
    exact ⟨y0, hy0, by rw [hx]; simp [tagW]⟩
  · intro y hy
    rw [Finset.mem_singleton] at hy
    exact hy ▸ hy0
  · simp [tagW]

/-- Floor bounds for the far points: `K a - 1 < ⌊K a⌋ ≤ K a`, `0 ≤ ⌊K a⌋`. -/
theorem floor_facts {K : ℝ} (hK : 0 ≤ K) (A : ℕ) :
    0 ≤ ⌊K * (A : ℝ)⌋ ∧ ((⌊K * (A : ℝ)⌋ : ℤ) : ℝ) ≤ K * A ∧ K * A - 1 ≤ ((⌊K * (A : ℝ)⌋ : ℤ) : ℝ) :=
  ⟨Int.floor_nonneg.mpr (mul_nonneg hK (Nat.cast_nonneg _)), Int.floor_le _, (Int.sub_one_lt_floor _).le⟩

theorem floor_facts2 {K : ℝ} (hK : 0 ≤ K) {A B : ℕ} (h : B = A) :
    0 ≤ ⌊K * (B : ℝ)⌋ ∧ ((⌊K * (B : ℝ)⌋ : ℤ) : ℝ) ≤ K * B ∧ K * A - 1 ≤ ((⌊K * (B : ℝ)⌋ : ℤ) : ℝ) := by
  subst h; exact floor_facts hK B

/-- **A core witness: the least-clock live candidate of the endpoint component** (margins `m = a_b`). -/
theorem coreWit (s : Bool) (hG : GeoHyp c.hist h.t a sep) (htg : ∀ b, tg b = a b.k)
    (hta : ∀ b : PX.FH.BirthRec, (F.P γ).a (b.k + 1) = a b.k) (hKA : 216 ≤ KA) (hKB : KB ≤ KA)
    (hbox : ∀ b ∈ c.hist, ∀ x ∈ QUBxRowsRef.bbox F γ L b.k b.S, Gd (KB - 1) tg b x)
    (hLam : ∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q)
    (hcs : ∀ Q ∈ c.hist, Q.k < h.t → ¬ Disjoint (gS Q) (act h) → Q ∈ cs)
    (hn : (act h).Nonempty) (hfree : ∀ y ∈ Reg cs KA tg (endS h s), ¬ FreeAt c h y)
    {b : PX.FH.BirthRec} (hb : LiveAt c.hist h.t b) (hbc : CandIn h (Reg cs KA tg (endS h s)) b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h (Reg cs KA tg (endS h s)) P → b.k ≤ P.k)
    (hown : QPBXTCCertP.OwnOK G c h (.core b)) :
    WitSpec F γ L G c cs KA KB tg h s (.core b) := by
  have hKA0 : 0 ≤ KA := by linarith
  have hA1 : 1 ≤ a b.k := hG.pos b.k
  have hAr : (1 : ℝ) ≤ (a b.k : ℝ) := by exact_mod_cast hA1
  obtain ⟨hbk, y0, hy0a, hy0U, hy0q⟩ := hbc
  have hbcs : b ∈ cs := hcs b hb.1 hbk (Finset.not_disjoint_iff.mpr ⟨y0, inQ_gS hG hb.1 hy0q, hy0a⟩)
  have hgdb : ∀ z, Gd KA tg b z → z ∈ Reg cs KA tg (endS h s) :=
    fun z hz => gd_sub_reg hbcs hy0U (gd_of_inQ hKA0 hy0q) hz
  have htag : tagW F γ (.core b) = a b.k := hta b
  have hmem : ∀ e', e' = endS h s → e' ∈ Reg cs KA tg (endS h s) := fun e' he => he ▸ mem_reg_self _
  set e := endS h s with he_def
  have he : e ∈ act h := endS_mem hn s
  have heU : e ∈ Reg cs KA tg e := mem_reg_self e
  -- the live candidate containing the endpoint
  obtain ⟨Q0, hQ0, hQ0k, hQ0e⟩ : ∃ Q0 ∈ c.hist, Q0.k < h.t ∧ InQ Q0 e := by
    have := hfree e heU
    simp only [FreeAt, not_and, not_forall, not_not] at this
    obtain ⟨Q0, hQ0, hQ0k, hQ0e⟩ := this he
    exact ⟨Q0, hQ0, hQ0k, hQ0e⟩
  obtain ⟨P', hP', hQP, hsub⟩ := hG.absorb Q0 hQ0 hQ0k
  have hP'e : InQ P' e := ⟨hsub.1.trans hQ0e.1, hQ0e.2.trans hsub.2⟩
  have hP'c : CandIn h (Reg cs KA tg e) P' := ⟨hP'.2.1, e, he, heU, hP'e⟩
  have hbP : b.k ≤ P'.k := hmin P' hP' hP'c
  have haP : a b.k ≤ a P'.k := hG.mono hbP
  have hP'cs : P' ∈ cs := hcs P' hP'.1 hP'.2.1 (Finset.not_disjoint_iff.mpr ⟨e, inQ_gS hG hP'.1 hP'e, he⟩)
  have haPr : (a b.k : ℝ) ≤ (a P'.k : ℝ) := by exact_mod_cast haP
  -- the far point of `P'`
  obtain ⟨hf0, hf1, hf2⟩ := floor_facts2 hKA0 (htg P')
  have hpe : far s P' ⌊KA * (tg P' : ℝ)⌋ ∈ Reg cs KA tg e :=
    gd_sub_reg hP'cs heU (gd_of_inQ hKA0 hP'e) (far_gd s P' hf0 hf1)
  have hpe1 := far_ge s (b := P') (y := e) ⌊KA * (tg P' : ℝ)⌋ hP'e
  have hpeA : KA * (a b.k : ℝ) - 1 ≤ sgnB s * ((far s P' ⌊KA * (tg P' : ℝ)⌋ - e : ℤ) : ℝ) := by
    have : KA * (a b.k : ℝ) ≤ KA * (a P'.k : ℝ) := mul_le_mul_of_nonneg_left haPr hKA0
    linarith
  have hsplit : ∀ (p z : ℤ), sgnB s * ((p - z : ℤ) : ℝ) =
      sgnB s * ((p - e : ℤ) : ℝ) - sgnB s * ((z - e : ℤ) : ℝ) := by
    intro p z; push_cast; ring
  refine ⟨hown, ?_, ?_, ?_, ?_⟩
  · -- InCompW
    intro x hx
    refine hgdb x ?_
    have := hbox b hb.1 x hx
    obtain ⟨g1, g2⟩ := this
    have h0 : (0 : ℝ) ≤ (tg b : ℝ) := Nat.cast_nonneg _
    have : (KB - 1) * (tg b : ℝ) ≤ KA * (tg b : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h0
    exact ⟨by linarith, by linarith⟩
  · -- S0 margin
    intro z hz
    rw [htag]
    obtain ⟨y, hya, hzR, hcase⟩ := s0_loc hG htg hKA hLam hcs (KA := KA) (tg := tg) hz
    have h216 : (216 : ℝ) * (a b.k : ℝ) ≥ 1 := by linarith
    -- the far point of `P'` works whenever `z` is not beyond the endpoint, or inside `Q` with a small tag
    have viaPe : sgnB s * ((z - e : ℤ) : ℝ) ≤ 0 →
        ∃ p ∈ Reg cs KA tg e, (KA - 216) * (a b.k : ℝ) ≤ sgnB s * ((p - z : ℤ) : ℝ) := by
      intro hz0
      refine ⟨_, hpe, ?_⟩
      rw [hsplit]
      linarith
    by_cases hU : Reg cs KA tg y = Reg cs KA tg e
    · rcases hcase with rfl | ⟨Q, hQ, hQcs, hQk, hyQ, hzQ⟩
      · exact viaPe (by have := endS_side s hn hya; simpa using this)
      · have hS := birthOK_of hG hQ
        have yU : y ∈ Reg cs KA tg e := hU ▸ mem_reg_self y
        by_cases hq : a b.k ≤ a Q.k
        · obtain ⟨g0, g1, g2⟩ := floor_facts2 hKA0 (htg Q)
          refine ⟨far s Q ⌊KA * (tg Q : ℝ)⌋, ?_, ?_⟩
          · exact gd_sub_reg hQcs yU (gS_gd hS (htg Q) hKA hyQ) (far_gd s Q g0 g1)
          · have := far_ge_g s hS ⌊KA * (tg Q : ℝ)⌋ hzQ
            have hqr : (a b.k : ℝ) ≤ (a Q.k : ℝ) := by exact_mod_cast hq
            have : (KA - 216) * (a b.k : ℝ) ≤ (KA - 216) * (a Q.k : ℝ) :=
              mul_le_mul_of_nonneg_left hqr (by linarith)
            linarith
        · push Not at hq
          refine ⟨_, hpe, ?_⟩
          have hw := gS_within s hS hyQ hzQ
          have hye := endS_side s hn hya
          have hqr : (a Q.k : ℝ) ≤ (a b.k : ℝ) := by exact_mod_cast hq.le
          have e1 : sgnB s * ((z - e : ℤ) : ℝ) = sgnB s * ((z - y : ℤ) : ℝ) + sgnB s * ((y - e : ℤ) : ℝ) := by
            push_cast; ring
          rw [hsplit]
          have : (216 : ℝ) * (a Q.k : ℝ) ≤ 216 * (a b.k : ℝ) := by linarith
          linarith
    · have := reg_side (cs := cs) (tg := tg) s hKA0 (endS_side s hn hya) hU hzR
      exact viaPe this.le
  · -- block margin
    intro x hx
    obtain ⟨g0, g1, g2⟩ := floor_facts2 hKA0 (htg b)
    refine ⟨far (!s) b ⌊KA * (tg b : ℝ)⌋, hgdb _ (far_gd _ b g0 g1), ?_⟩
    rw [htag]
    obtain ⟨x1, x2⟩ := hbox b hb.1 x hx
    have hr : (tg b : ℝ) = (a b.k : ℝ) := by rw [htg b]
    rw [hr] at x1 x2
    cases s <;> simp only [far, sgnB, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true] <;>
      push_cast <;> linarith
  · -- width
    refine ⟨Finset.Icc (b.B.lo - (a b.k : ℤ)) (b.B.lo + (a b.k : ℤ)), ?_, ?_⟩
    · intro y hy
      obtain ⟨y1, y2⟩ := Finset.mem_Icc.mp hy
      refine hgdb y ?_
      have y1' : ((b.B.lo : ℤ) : ℝ) - (a b.k : ℝ) ≤ y := by exact_mod_cast y1
      have y2' : (y : ℝ) ≤ ((b.B.lo : ℤ) : ℝ) + (a b.k : ℝ) := by exact_mod_cast y2
      have hle : (b.B.lo : ℝ) ≤ b.B.hi := by exact_mod_cast b.B.le
      have hr : (tg b : ℝ) = (a b.k : ℝ) := by rw [htg b]
      unfold Gd
      rw [hr]
      have : (1 : ℝ) * (a b.k : ℝ) ≤ KA * (a b.k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rw [htag, Int.card_Icc]
      omega

end Choice

end QRYCDist
