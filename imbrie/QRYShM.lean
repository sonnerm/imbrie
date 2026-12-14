import imbrie.PPDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef
import imbrie.QPPiv9bSafe
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QRYCPiv
import imbrie.QRYSh
import imbrie.QXFinal3

/-! # QRYShM · the margin of the least-clock live witness, the pad difference, and `safeK⁺`

Lean form of `QR_YSH_log.md` §2 (paper there). New file; no existing file edited.

* `s0_far` (record level, the hypotheses of `QPPiv9b.safeK_of_minLive`): every site of `S0` outside `B_b` lies
  more than `pd + 662 a_b` from `B_b`. Act sites lie beyond `pd + 1730 a`, later live births beyond
  `sep > pd + 1730 a`, and good smaller live births beyond `pd + 1298a − 1080 a_P ≥ pd + 662 a`, using
  `17 a_P ≤ 10 a`. Hence `boxU_far`: more than `446 a_b` from `boxU b`.
* `legs_far`: for a frozen earlier birth `b'` with `boxU b' ⊄ boxU b`, and given the pad room
  `padK b' + 216 a_{b'} + 318 a_b ≤ pd`, the two legs sum to `≥ 318 a_b`. This holds for all
  `q ∈ boxU b, z ∈ qS b', w ∈ gS b', y ∈ S0`. Exact: `446 − 216·10/17 = 318.94…`.
* `padK_diff_F3g`: `padK k' + 5087 a_{k+1} ≤ padK k` for `k' < k` at F3g. This gives the pad room
  (`padRoom_F3g`).
* `safeKP c⁺` (`safeK⁺` with the constant as a parameter): `safeKP_mono` and
  `safeKP_of_minLive` (at `c⁺ = 318`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QXFinal3

namespace QRYShM

open PP PX.FH QPT2Cat QPBXTCCert QPBXTCCls QPGeoFz QPPiv9b

section Margin
variable (F : RuleFam) (γ : ℝ) {c : T2Class} {h : KRow} {R : Set ℤ} {b : BirthRec} {a sep : ℕ → ℕ}

/-- **The `S0` margin of the least-clock live witness.** -/
theorem s0_far (G : GeoHyp c.hist h.t a sep) {pd : ℕ}
    (hsepb : (pd : ℤ) + 1730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 1730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 1730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k) :
    ∀ y ∈ S0 c h, (b.B.lo ≤ y ∧ y ≤ b.B.hi) ∨ b.B.hi + (pd + 662 * (a b.k : ℤ)) < y ∨
      y < b.B.lo - (pd + 662 * (a b.k : ℤ)) := by
  have hS : ∀ Q ∈ c.hist, Q.S.lo ≤ Q.B.lo ∧ Q.B.hi ≤ Q.S.hi ∧ Q.S.hi - Q.S.lo + 1 ≤ 216 * (a Q.k : ℤ) ∧
      Q.B.lo ≤ Q.B.hi := by
    intro Q hQ
    have h1 := G.BS Q hQ
    have h2 := G.gl Q hQ
    have h3 := len_eq Q.S
    have h4 := Q.B.le
    refine ⟨h1.1, h1.2, ?_, h4⟩
    have : ((Q.S.len : ℕ) : ℤ) ≤ ((216 * a Q.k : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    omega
  have hbS := hS b hb.1
  have actB : ∀ y ∈ act h, b.B.lo - (pd + 1730 * a b.k) ≤ y → y ≤ b.B.hi + (pd + 1730 * a b.k) →
      b.B.lo ≤ y ∧ y ≤ b.B.hi := by
    intro y hy h1 h2
    have hyR := hR y h1 h2
    have hnf := hfree y hyR
    simp only [FreeAt, not_and, not_forall, not_not] at hnf
    obtain ⟨Q, hQ, hQt, hQy⟩ := hnf hy
    obtain ⟨P, hP, -, hsub⟩ := G.absorb Q hQ hQt
    have hPy : InQ P y := ⟨hsub.1.trans hQy.1, hQy.2.trans hsub.2⟩
    have hk := hmin P hP ⟨hP.2.1, y, hy, hyR, hPy⟩
    by_cases hPb : P = b
    · subst hPb; exact hPy
    · have hs := G.sepL b P hb hP (Ne.symm hPb) hk
      have hg := gap_le_of_near (d := pd + 1730 * a b.k) (I := b.B) (J := P.B)
        ⟨by have := hPy.1; have := hPy.2; omega, by have := hPy.1; have := hPy.2; omega⟩ (by positivity)
      omega
  let D : ℤ := pd + 1298 * a b.k
  let bad : BirthRec → Prop := fun P => P ≠ b ∧ a P.k < a b.k ∧ Near (D - 1080 * a P.k) P.B b.B
  let W := Wset c h fun P => P = b ∨ ¬ bad P
  have badK : ∀ P, LiveAt c.hist h.t P → bad P → P.k < b.k := by
    intro P _ hP
    by_contra hk
    have := G.mono (le_of_not_gt hk)
    exact absurd hP.2.1 (not_lt.mpr this)
  have noReach : ∀ P, LiveAt c.hist h.t P → bad P → ∀ Q ∈ c.hist, Q.k ≤ P.k → Q.B.Sub P.B →
      ∀ w, Q.S.lo ≤ w → w ≤ Q.S.hi → w ∉ W := by
    intro P hP hbad Q hQ hQP hsub w hw1 hw2 hwW
    have hQS := hS Q hQ
    have hPS := hS P hP.1
    have haQ : a Q.k ≤ a P.k := G.mono hQP
    have hPk := badK P hP hbad
    have hsP := G.sepL P b hP hb hbad.1 hPk.le
    have hsG := G.sepG P.k
    obtain ⟨hne, hlt, hn1, hn2⟩ := hbad
    unfold Iv.Sub at hsub
    have hwlo : P.B.lo - 216 * (a P.k : ℤ) ≤ w := by omega
    have hwhi : w ≤ P.B.hi + 216 * (a P.k : ℤ) := by omega
    have notB : ¬ (b.B.lo ≤ w ∧ w ≤ b.B.hi) := by
      rintro ⟨h1, h2⟩
      have hg := gap_le_of_near (d := 216 * a P.k) (I := P.B) (J := b.B)
        ⟨by omega, by omega⟩ (by positivity)
      omega
    rcases mem_Wset.mp hwW with hwa | ⟨P', hP', hg', hw'⟩
    · exact notB (actB w hwa (by omega) (by omega))
    · rcases hg' with rfl | hnb
      · exact notB hw'
      · have hPP' : P ≠ P' := fun e => hnb (e ▸ ⟨hne, hlt, hn1, hn2⟩)
        have hP'S := hS P' hP'.1
        have hgap := gap_le_of_near (d := 216 * a P.k) (I := P.B) (J := P'.B)
          ⟨by omega, by omega⟩ (by positivity)
        by_cases hkk : P.k ≤ P'.k
        · have := G.sepL P P' hP hP' hPP' hkk
          omega
        · have hr := G.ratio P.k P'.k (lt_of_not_ge hkk)
          have hmo := G.mono (le_of_lt (lt_of_not_ge hkk))
          apply hnb
          refine ⟨fun e => ?_, lt_of_le_of_lt hmo hlt, ?_, ?_⟩
          · subst e; exact notB hw'
          · omega
          · omega
  have hcl : affStep c h.t W ⊆ W := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hx
    obtain ⟨Q, hQf, hxQ⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hQ, hQt, hdis⟩ := Finset.mem_filter.mp hQf
    have hQ' := List.mem_toFinset.mp hQ
    obtain ⟨P, hP, hQP, hsub⟩ := G.absorb Q hQ' hQt
    have hxP : P.B.lo ≤ x ∧ x ≤ P.B.hi := by
      simp only [qS, Finset.mem_Icc] at hxQ
      exact ⟨hsub.1.trans hxQ.1, hxQ.2.trans hsub.2⟩
    by_cases hbad : bad P
    · exfalso
      obtain ⟨w, hwg, hwW⟩ := Finset.not_disjoint_iff.mp hdis
      simp only [gS, Finset.mem_Icc] at hwg
      exact noReach P hP hbad Q hQ' hQP hsub w hwg.1 hwg.2 hwW
    · exact mem_Wset.mpr (Or.inr ⟨P, hP, Or.inr hbad, hxP⟩)
  have hS0 : S0 c h ⊆ W := S0_sub_of_closed (fun x hx => mem_Wset.mpr (Or.inl hx)) hcl
  -- the margin
  intro y hy
  by_contra hcon
  simp only [not_or, not_and, not_lt] at hcon
  obtain ⟨hin, hr1, hr2⟩ := hcon
  rcases mem_Wset.mp (hS0 hy) with hya | ⟨P, hP, hg, hyP⟩
  · have := actB y hya (by omega) (by omega)
    exact absurd this.2 (by have := hin this.1; omega)
  · have hPS := hS P hP.1
    rcases hg with rfl | hnb
    · exact absurd hyP.2 (by have := hin hyP.1; omega)
    · have hPb : P ≠ b := by rintro rfl; exact absurd hyP.2 (by have := hin hyP.1; omega)
      by_cases hk : b.k ≤ P.k
      · have := G.sepL b P hb hP (Ne.symm hPb) hk
        have hg := gap_le_of_near (d := pd + 662 * a b.k) (I := b.B) (J := P.B)
          ⟨by omega, by omega⟩ (by positivity)
        omega
      · have hr := G.ratio b.k P.k (lt_of_not_ge hk)
        have hpos := G.pos b.k
        apply hnb
        refine ⟨hPb, by omega, ?_, ?_⟩
        · show P.B.lo ≤ b.B.hi + (D - 1080 * a P.k)
          omega
        · show b.B.lo ≤ P.B.hi + (D - 1080 * a P.k)
          omega

/-- **The `boxU` margin**: a site of `S0` outside `B_b` is more than `446 a_b` from every point of `boxU b`. -/
theorem boxU_far (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hsepb : (pd : ℤ) + 1730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 1730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 1730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k) :
    ∀ y ∈ S0 c h, y ∉ qS b → ∀ q ∈ boxU F γ b, 446 * (a b.k : ℤ) < |q - y| := by
  intro y hy hyq q hq
  have hbS := G.BS b hb.1
  have hgl := G.gl b hb.1
  have hl := len_eq b.S
  have hgl' : ((b.S.len : ℕ) : ℤ) ≤ ((216 * a b.k : ℕ) : ℤ) := by exact_mod_cast hgl
  push_cast at hgl'
  simp only [qS, Finset.mem_Icc] at hyq
  simp only [boxU, Finset.mem_Icc, hpd] at hq
  have h1 := le_abs_self (q - y)
  have h2 := neg_abs_le (q - y)
  have hBl := b.B.le
  unfold Iv.Sub at hbS
  rcases s0_far (G := G) hsepb hR hfree hb hmin y hy with hin | hr | hl'
  · exact absurd hin hyq
  · omega
  · omega

/-- **The two legs at the least-clock live witness** sum to `≥ 318 a_b` for every frozen earlier birth whose
box is not inside `boxU b`, given the pad room. -/
theorem legs_far (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hsepb : (pd : ℤ) + 1730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 1730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 1730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k)
    {b' : BirthRec} (hb' : b' ∈ c.hist) (hk : b'.k < b.k)
    (hroom : padK F γ b'.k + 216 * a b'.k + 318 * a b.k ≤ pd)
    (hnot : ¬ boxU F γ b' ⊆ boxU F γ b) :
    ∀ q ∈ boxU F γ b, ∀ z ∈ qS b', ∀ w ∈ gS b', ∀ y ∈ S0 c h,
      318 * (a b.k : ℤ) ≤ |q - z| + |w - y| := by
  intro q hq z hz w hw y hy
  have hbS := G.BS b hb.1
  have hgl := G.gl b hb.1
  have hl := len_eq b.S
  have hgl' : ((b.S.len : ℕ) : ℤ) ≤ ((216 * a b.k : ℕ) : ℤ) := by exact_mod_cast hgl
  push_cast at hgl'
  have hbS' := G.BS b' hb'
  have hgl2 := G.gl b' hb'
  have hl2 := len_eq b'.S
  have hgl2' : ((b'.S.len : ℕ) : ℤ) ≤ ((216 * a b'.k : ℕ) : ℤ) := by exact_mod_cast hgl2
  push_cast at hgl2'
  have hr := G.ratio b.k b'.k hk
  have hr' : 17 * (a b'.k : ℤ) ≤ 10 * a b.k := by exact_mod_cast hr
  have hroom' : ((padK F γ b'.k + 216 * a b'.k + 318 * a b.k : ℕ) : ℤ) ≤ (pd : ℤ) := by
    exact_mod_cast hroom
  push_cast at hroom'
  unfold Iv.Sub at hbS hbS'
  simp only [qS, gS, Finset.mem_Icc] at hz hw
  have hq' := hq
  simp only [boxU, Finset.mem_Icc, hpd] at hq'
  have a1 := le_abs_self (q - z); have a2 := neg_abs_le (q - z)
  have a3 := le_abs_self (w - y); have a4 := neg_abs_le (w - y)
  have hBl := b.B.le
  by_cases hyq : y ∈ qS b
  · simp only [qS, Finset.mem_Icc] at hyq
    by_contra hlt
    apply hnot
    intro x hx
    simp only [boxU, Finset.mem_Icc, hpd] at hx ⊢
    omega
  · have := boxU_far F γ G hpd hsepb hR hfree hb hmin y hy hyq q hq
    rcases abs_cases (q - y) with ⟨e5, _⟩ | ⟨e5, _⟩ <;> omega

end Margin

/-! ## The pad difference at F3g -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **Pad difference**: `padK k' + 5087 a_{k+1} ≤ padK k` for `k' < k` at F3g. -/
theorem padK_diff_F3g {k' k : ℕ} (hk : k' < k) :
    padK (F3g Crec P q) γ k' + 5087 * QRYC.aFg Crec P q k ≤ padK (F3g Crec P q) γ k := by
  have hr := QRYC.aF_ratiog (Crec := Crec) (P := P) (q := q) k k' hk
  have hm := QRYSh.reach_mono (F3g Crec P q).bp ((F3g Crec P q).P γ) (show k' + 1 ≤ k + 1 by omega)
  have e1 : (F3g Crec P q).bp.Kcmp = 12145 := rfl
  have e2 : (F3g Crec P q).bp.Cinv = 210 := rfl
  have ea : ∀ j, ((F3g Crec P q).P γ).a (j + 1) = QRYC.aFg Crec P q j := fun _ => rfl
  unfold padK
  rw [e1, e2, ea, ea]
  omega

/-- **The pad room of `legs_far` at F3g** (with `a = aFg`): `padK b' + 216 a_{b'} + 318 a_b ≤ padK b`. -/
theorem padRoom_F3g {k' k : ℕ} (hk : k' < k) :
    padK (F3g Crec P q) γ k' + 216 * QRYC.aFg Crec P q k' + 318 * QRYC.aFg Crec P q k ≤
      padK (F3g Crec P q) γ k := by
  have h := padK_diff_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) hk
  have hr := QRYC.aF_ratiog (Crec := Crec) (P := P) (q := q) k k' hk
  omega

end F3g

/-! ## `safeK⁺` -/

section Plus
variable (F : RuleFam) (γ : ℝ)

/-- **`safeK⁺` with constant `c⁺`**: `safeK` (at `d* = 2`), and for every frozen birth of an earlier clock whose
box is not inside `boxU b`, the two legs sum to `≥ c⁺ m_b`. -/
def safeKP (cplus : ℝ) (c : T2Class) (h : KRow) (b : BirthRec) : Prop :=
  safeK F γ 2 c h b ∧
    ∀ b' ∈ c.hist, b' ∈ c.piv → b'.k < b.k → ¬ boxU F γ b' ⊆ boxU F γ b →
      ∀ q ∈ boxU F γ b, ∀ z ∈ qS b', ∀ w ∈ gS b', ∀ y ∈ S0 c h,
        cplus * ((F.P γ).a (b.k + 1) : ℝ) ≤ ((|q - z| + |w - y| : ℤ) : ℝ)

/-- The constant is antitone: `safeK⁺` at `c⁺` gives it at every smaller `c⁺`. -/
theorem safeKP_mono {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) {c : T2Class} {h : KRow} {b : BirthRec}
    (hs : safeKP F γ c₂ c h b) : safeKP F γ c₁ c h b := by
  refine ⟨hs.1, fun b' h1 h2 h3 h4 q hq z hz w hw y hy => le_trans ?_ (hs.2 b' h1 h2 h3 h4 q hq z hz w hw y hy)⟩
  exact mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)

/-- **`safeK⁺` at `c⁺ = 318` at the least-clock live witness** (record level, the hypotheses of
`safeK_of_minLive` plus the pad room for every earlier frozen birth). -/
theorem safeKP_of_minLive {c : T2Class} {h : KRow} {R : Set ℤ} {b : BirthRec} {a sep : ℕ → ℕ}
    (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hm : (F.P γ).a (b.k + 1) = a b.k)
    (hsepb : (pd : ℤ) + 1730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 1730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 1730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k)
    (hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK F γ b'.k + 216 * a b'.k + 318 * a b.k ≤ pd) :
    safeKP F γ 318 c h b := by
  refine ⟨safeK_of_minLive F γ G hpd hm hsepb hR hfree hb hmin, ?_⟩
  intro b' hb' _ hk hnot q hq z hz w hw y hy
  have := legs_far F γ G hpd hsepb hR hfree hb hmin hb' hk (hroom b' hb' hk) hnot q hq z hz w hw y hy
  rw [hm]
  exact_mod_cast this

end Plus

end QRYShM
