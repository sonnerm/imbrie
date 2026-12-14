import imbrie.QPPiv9bReg
import imbrie.QPRun
import imbrie.PPDefs
import imbrie.QPT2CatCode
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef

/-! # QPPiv9bSafe · the least-clock live candidate is `safeK` (M8a, task 1, abstract form)

Round-2 follow-up of M8a (2026-12-08). Log: `QP_PIV9B_log.md`. New file; no existing file edited.

Record-level theorem `safeK_of_minLive`: for a row `h` of a class `c` and a set `R` of sites, if
* the history `H = c.hist` satisfies the register facts `GeoHyp` at `t = h.t` (absorption into live births,
  "a later birth meeting a live one contains it", `sep`-separation of distinct live births, `B ⊆ S`,
  `|S| ≤ 216 a`, tags monotone with ratio `≥ 17/10`, `216 a < sep a`),
* `R` contains every site within `pd + 1730 a_b` of the quantum interval of `b` (`pd` = the pad of `b`), and
  `pd + 1730 a_b < sep a_b`,
* no active site of `R` is free, and
* `b` is a LIVE candidate of `R` of least clock among the live candidates,
then `b` is `safeK F γ 2` for `h`.

**Proof (paper = Lean).** (i) is "a later birth meeting a live one contains it". For (iii), let `N` be the
sites within `2 a_b` of the unclipped box of `b`. Call a live birth `P ≠ b` *bad* if `a_P < a_b` and `B_P`
meets the `(D − 1080 a_P)`-neighbourhood of `B_b` (`D = pd + 1298 a_b`). The set
`W = act h ∪ ⋃ {B_P : P live, P = b or P not bad}` contains the changed sites and is closed under the step of
`S0` (`QPGeoFz.affStep`): a birth `Q` lies in a live `P` (absorption); if `P` were bad, the guard of `Q`
(within `216 a_P` of `B_P`) would meet `W`, i.e. (α) an active site, which lies in `R` and hence in the
quantum interval of a live candidate, which must be `b` (any other is `sep a_b`-far), but `B_b` is
`sep a_P > 216 a_P` away from `B_P`; or (β) `B_b` (same); or (β') `B_{P'}` of a good live `P' ≠ b`, which by
separation has `a_{P'} ≤ (10/17) a_P`, and then `P'` is bad (the slack `1080 (a_P − a_{P'}) ≥ 432 a_P`
absorbs the drift `2 · 216 a_P`). Hence `S0 ⊆ W` (`QPGeoFz.S0_sub_of_closed`), and `W` meets `N` only in
`B_b`: an active site in `N` is in `B_b` (as in (α)), and a good live `P ≠ b` meeting `N` would be bad.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QPRun

namespace QPPiv9b

open PP PX.FH QPT2Cat QPBXTCCert QPBXTCCls QPGeoFz

/-! ## 1. Helpers -/

/-- `I` and `J` meet after padding by `d`. -/
def Near (d : ℤ) (I J : Iv) : Prop := I.lo ≤ J.hi + d ∧ J.lo ≤ I.hi + d

theorem gap_le_of_near {d : ℤ} {I J : Iv} (h : Near d I J) (hd : 0 ≤ d) : (I.gap J : ℤ) ≤ d := by
  unfold Iv.gap
  obtain ⟨h1, h2⟩ := h
  have := I.le
  have := J.le
  rw [Int.toNat_of_nonneg (le_max_left _ _)]
  omega

private theorem gap_le_of_site {d x : ℤ} {I J : Iv}
    (hlo : I.lo - d ≤ x) (hhi : x ≤ I.hi + d) (hx : J.lo ≤ x ∧ x ≤ J.hi) (hd : 0 ≤ d) :
    (I.gap J : ℤ) ≤ d :=
  gap_le_of_near ⟨sub_le_iff_le_add.mp (hlo.trans hx.2), hx.1.trans hhi⟩ hd

theorem len_eq (I : Iv) : (I.len : ℤ) = I.hi - I.lo + 1 := by
  unfold Iv.len
  have := I.le
  rw [Int.toNat_of_nonneg (by omega)]

/-- **The register facts the safety argument reads** (all proved on the run: `QPPiv9bRun`). -/
structure GeoHyp (H : Hist) (t : ℕ) (a sep : ℕ → ℕ) : Prop where
  absorb : ∀ Q ∈ H, Q.k < t → ∃ P, LiveAt H t P ∧ Q.k ≤ P.k ∧ Q.B.Sub P.B
  disj : ∀ P b', LiveAt H t P → b' ∈ H → P.k < b'.k → b'.k < t → ¬ b'.B.Meets P.B
  sepL : ∀ P P', LiveAt H t P → LiveAt H t P' → P ≠ P' → P.k ≤ P'.k → sep (a P.k) < P.B.gap P'.B
  BS : ∀ Q ∈ H, Q.B.Sub Q.S
  gl : ∀ Q ∈ H, Q.S.len ≤ 216 * a Q.k
  mono : Monotone a
  ratio : ∀ k k', k' < k → 17 * a k' ≤ 10 * a k
  pos : ∀ k, 0 < a k
  sepG : ∀ k, 216 * a k < sep (a k)

/-- The closed set of the argument: the changed sites and the quantum intervals of the good live births. -/
def Wset (c : T2Class) (h : KRow) (good : BirthRec → Prop) : Finset ℤ :=
  act h ∪ (c.hist.toFinset.filter fun P => LiveAt c.hist h.t P ∧ good P).biUnion qS

theorem mem_Wset {c : T2Class} {h : KRow} {good : BirthRec → Prop} {x : ℤ} :
    x ∈ Wset c h good ↔ x ∈ act h ∨ ∃ P, LiveAt c.hist h.t P ∧ good P ∧ P.B.lo ≤ x ∧ x ≤ P.B.hi := by
  unfold Wset
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, qS,
    Finset.mem_Icc]
  constructor
  · rintro (hx | ⟨P, ⟨-, hP, hg⟩, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨P, hP, hg, hx⟩
  · rintro (hx | ⟨P, hP, hg, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨P, ⟨hP.1, hP, hg⟩, hx⟩

/-! ## 2. The theorem -/

section Safe
variable (F : RuleFam) (γ : ℝ) {c : T2Class} {h : KRow} {R : Set ℤ} {b : BirthRec} {a sep : ℕ → ℕ}

/-- **The least-clock live candidate is safe** (record level). -/
theorem safeK_of_minLive (G : GeoHyp c.hist h.t a sep) {pd : ℕ} (hpd : padK F γ b.k = pd)
    (hm : (F.P γ).a (b.k + 1) = a b.k)
    (hsepb : (pd : ℤ) + 1730 * a b.k < sep (a b.k))
    (hR : ∀ z : ℤ, b.B.lo - (pd + 1730 * a b.k) ≤ z → z ≤ b.B.hi + (pd + 1730 * a b.k) → z ∈ R)
    (hfree : ∀ y ∈ R, ¬ FreeAt c h y) (hb : LiveAt c.hist h.t b)
    (hmin : ∀ P, LiveAt c.hist h.t P → CandIn h R P → b.k ≤ P.k) :
    safeK F γ 2 c h b := by
  -- interval facts of a birth of the history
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
  -- an active site near `b` lies in `B_b`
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
      have hg := gap_le_of_site (J := P.B) h1 h2 hPy (by positivity)
      omega
  -- the bad live births
  let D : ℤ := pd + 1298 * a b.k
  let bad : BirthRec → Prop := fun P => P ≠ b ∧ a P.k < a b.k ∧ Near (D - 1080 * a P.k) P.B b.B
  let W := Wset c h fun P => P = b ∨ ¬ bad P
  have badK : ∀ P, LiveAt c.hist h.t P → bad P → P.k < b.k := by
    intro P _ hP
    by_contra hk
    have := G.mono (le_of_not_gt hk)
    exact absurd hP.2.1 (not_lt.mpr this)
  -- a guard reaching `W` from inside a bad live birth is impossible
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
    have hw : P.B.lo - 216 * (a P.k : ℤ) ≤ w ∧ w ≤ P.B.hi + 216 * (a P.k : ℤ) := by
      obtain ⟨hlo, hhi⟩ := hsub
      omega
    -- `w ∈ B_b` is impossible
    have notB : ¬ (b.B.lo ≤ w ∧ w ≤ b.B.hi) := by
      intro hwB
      have hg := gap_le_of_site hw.1 hw.2 hwB (by positivity)
      omega
    rcases mem_Wset.mp hwW with hwa | ⟨P', hP', hg', hw'⟩
    · exact notB (actB w hwa (by omega) (by omega))
    · rcases hg' with rfl | hnb
      · exact notB hw'
      · have hPP' : P ≠ P' := fun e => hnb (e ▸ ⟨hne, hlt, hn1, hn2⟩)
        have hgap := gap_le_of_site hw.1 hw.2 hw' (by positivity)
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
  -- `W` is closed under the step of `S0`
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
  -- the three clauses
  refine ⟨?_, ?_, ?_⟩
  · intro b' hb' h1 h2
    have hnm := G.disj b b' hb hb' h1 h2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [qS, Finset.mem_Icc] at hx1 hx2
    exact hnm ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩
  · rw [hm]
    have := G.pos b.k
    positivity
  · intro q hq y hy
    rw [hm]
    obtain ⟨hyS, hyq⟩ := Finset.mem_sdiff.mp hy
    simp only [qS, Finset.mem_Icc] at hyq
    simp only [boxU, Finset.mem_Icc, hpd] at hq
    by_contra hlt
    push Not at hlt
    have hlt' : |q - y| < 2 * (a b.k : ℤ) + 1 := by
      have h2 : ((|q - y| : ℤ) : ℝ) < ((2 * (a b.k : ℤ) + 1 : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        push_cast at hlt ⊢
        exact hlt
      exact_mod_cast h2
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hlt'
    have hy1 : b.B.lo - (pd + 218 * (a b.k : ℤ)) ≤ y := by omega
    have hy2 : y ≤ b.B.hi + (pd + 218 * (a b.k : ℤ)) := by omega
    rcases mem_Wset.mp (hS0 hyS) with hya | ⟨P, hP, hg, hyP⟩
    · exact hyq (actB y hya (by omega) (by omega))
    · have hPb : P ≠ b := fun e => hyq (e ▸ hyP)
      rcases hg with e | hnb
      · exact hPb e
      · by_cases hk : b.k ≤ P.k
        · have := G.sepL b P hb hP (Ne.symm hPb) hk
          have hg := gap_le_of_site hy1 hy2 hyP (by positivity)
          omega
        · have hr := G.ratio b.k P.k (lt_of_not_ge hk)
          have hpos := G.pos b.k
          apply hnb
          refine ⟨hPb, by omega, ?_, ?_⟩
          · show P.B.lo ≤ b.B.hi + (D - 1080 * a P.k)
            omega
          · show b.B.lo ≤ P.B.hi + (D - 1080 * a P.k)
            omega

end Safe

end QPPiv9b
