import imbrie.QRL6V2
import imbrie.PPDefs
import imbrie.QPT2Cover
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPPiv9bReg

/-! # QRL6V2H · H1 v2: the component diameter `d_U ≤ 4 K_A M_U` (proof)

Log: `QR_L6V2_log.md`. New file.

**Pure part (§1).** `Near B D z` means `z` lies within `D` of the interval `B`. `DHyp cs K_A λ σ tg`:
* every quantum interval has length `≤ λ·tag`;
* any two distinct cores with `tg b ≤ tg b'` either nest (`B ⊆ B'`), or every site within `D` of `B` and
  `D'` of `B'` has `D + D' > σ·tg b` (they are `> σ·tg b` apart).

`path_near`: on an overlap path (consecutive guards meet) whose tags are at most `tg r`, every guard
lies within `(3/2) K_A tg r` of `B_r`. Proof by strong induction on the length. Split the path at `r`;
on each side the maximum `r₂` of that side controls the side (induction hypothesis). The side meets
`Gd r`, so either `B_{r₂} ⊆ B_r`, or `σ tg r₂ < (3/2)K_A tg r₂ + K_A tg r`, which makes `r₂` tiny.
Needs `2λ + (15/2)K_A ≤ σ`. Then `pureCompDiam_of_DHyp` gives the diameter `≤ λM + 3K_A M ≤ 4K_A M`
for `K_A ≥ λ`.

**Physical part (§2).** `DHyp` holds for every sublist of a locally admissible history (`LAdm`):
* same clock: `SameClockSep`;
* earlier clock: core persistence (`core_persist`: the core holding `B_b` survives with tag
  `≥ a_{b.k}` until clock `b'.k`) plus `LAdm.far`.
At F3g: `λ = 216`, `σ = 10^16`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPT2Cover QPBXTCStop QXFinal3

namespace QRL6V2H

open PP PX.FH QPBXTCCls QPClsWin QPPiv9b

/-! ## 1. Pure part -/

section Pure

/-- `z` lies within `D` of the interval `B`. -/
def Near (B : Iv) (D : ℝ) (z : ℝ) : Prop := (B.lo : ℝ) - D ≤ z ∧ z ≤ (B.hi : ℝ) + D

/-- Two guards meet. -/
def Ov (KA : ℝ) (tg : BirthRec → ℕ) (b c : BirthRec) : Prop := ∃ x : ℤ, Gd KA tg b x ∧ Gd KA tg c x

/-- **The dichotomy hypotheses.** -/
structure DHyp (cs : List BirthRec) (lam sig : ℝ) (tg : BirthRec → ℕ) : Prop where
  len : ∀ b ∈ cs, (b.B.hi : ℝ) - b.B.lo ≤ lam * tg b
  dich : ∀ b ∈ cs, ∀ b' ∈ cs, b ≠ b' → tg b ≤ tg b' →
    b.B.Sub b'.B ∨ ∀ (z D D' : ℝ), Near b.B D z → Near b'.B D' z → sig * tg b < D + D'

theorem ov_symm {KA : ℝ} {tg : BirthRec → ℕ} {b c : BirthRec} (h : Ov KA tg b c) : Ov KA tg c b := by
  obtain ⟨x, h1, h2⟩ := h; exact ⟨x, h2, h1⟩

/-- **One side of the split.** `r :: l` is an overlap path, all of `l` has tag `≤ tg r`, and the path `l`
satisfies the claim at its own maximum. Then every guard of `l` lies within `(3/2) K_A tg r` of `B_r`. -/
theorem side_near {cs : List BirthRec} {KA lam sig : ℝ} {tg : BirthRec → ℕ} (hD : DHyp cs lam sig tg)
    (hK : 0 ≤ KA) (_hlam : 0 ≤ lam) (hsig : 2 * lam + 15 / 2 * KA ≤ sig)
    {r : BirthRec} (hr : r ∈ cs) {l : List BirthRec} (hl : (r :: l).IsChain (Ov KA tg))
    (hlc : ∀ c ∈ l, c ∈ cs) (hmax : ∀ c ∈ l, tg c ≤ tg r)
    (ih : ∀ r₂ ∈ l, (∀ c ∈ l, tg c ≤ tg r₂) → ∀ c ∈ l, ∀ y : ℤ, Gd KA tg c y →
      Near r₂.B (3 / 2 * KA * tg r₂) y) :
    ∀ c ∈ l, ∀ y : ℤ, Gd KA tg c y → Near r.B (3 / 2 * KA * tg r) y := by
  intro c hc y hy
  cases l with
  | nil => simp at hc
  | cons h l' =>
    obtain ⟨r₂, hr₂, hm₂⟩ := (h :: l').toFinset.exists_max_image tg ⟨h, by simp⟩
    rw [List.mem_toFinset] at hr₂
    have hm₂' : ∀ c ∈ h :: l', tg c ≤ tg r₂ := fun c hc => hm₂ c (List.mem_toFinset.mpr hc)
    have hyn := ih r₂ hr₂ hm₂' c hc y hy
    obtain ⟨z, hz1, hz2⟩ : Ov KA tg r h := (List.isChain_cons_cons.mp hl).1
    have hzn := ih r₂ hr₂ hm₂' h (by simp) z hz2
    have hzr : Near r.B (KA * tg r) z := hz1
    have hM : (tg r₂ : ℝ) ≤ tg r := by exact_mod_cast hmax r₂ hr₂
    have hM0 : (0 : ℝ) ≤ tg r₂ := Nat.cast_nonneg _
    by_cases he : r₂ = r
    · subst he; exact hyn
    rcases hD.dich r₂ (hlc r₂ hr₂) r hr he (hmax r₂ hr₂) with hs | hfar
    · have h1 : ((r.B.lo : ℤ) : ℝ) ≤ r₂.B.lo := by exact_mod_cast hs.1
      have h2 : ((r₂.B.hi : ℤ) : ℝ) ≤ r.B.hi := by exact_mod_cast hs.2
      have h3 : 3 / 2 * KA * (tg r₂ : ℝ) ≤ 3 / 2 * KA * tg r := by nlinarith
      exact ⟨by linarith [hyn.1], by linarith [hyn.2]⟩
    · have hf := hfar z _ _ hzn hzr
      have hlen := hD.len r₂ (hlc r₂ hr₂)
      -- `(sig − (3/2)K_A) tg r₂ < K_A tg r`, hence `(lam + 3 K_A) tg r₂ ≤ (1/2) K_A tg r`
      have key : (lam + 3 * KA) * (tg r₂ : ℝ) ≤ 1 / 2 * KA * tg r := by nlinarith
      exact ⟨by nlinarith [hyn.1, hzn.2, hzr.1], by nlinarith [hyn.2, hzn.1, hzr.2]⟩

/-- **The path lemma.** -/
theorem path_near {cs : List BirthRec} {KA lam sig : ℝ} {tg : BirthRec → ℕ} (hD : DHyp cs lam sig tg)
    (hK : 0 ≤ KA) (hlam : 0 ≤ lam) (hsig : 2 * lam + 15 / 2 * KA ≤ sig) :
    ∀ (n : ℕ) (l : List BirthRec), l.length = n → l.IsChain (Ov KA tg) → (∀ c ∈ l, c ∈ cs) →
      ∀ r ∈ l, (∀ c ∈ l, tg c ≤ tg r) → ∀ c ∈ l, ∀ y : ℤ, Gd KA tg c y →
        Near r.B (3 / 2 * KA * tg r) y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro l hn hch hcs r hr hmax c hc y hy
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
  have hlen₁ : l₁.length < n := by rw [← hn]; simp
  have hlen₂ : l₂.length < n := by rw [← hn]; simp; omega
  rcases List.mem_append.mp hc with hc1 | hc2
  · -- left side, reversed
    have hch' : (r :: l₁.reverse).IsChain (Ov KA tg) := by
      have h1 : (l₁ ++ [r]).IsChain (Ov KA tg) := by
        have := hch
        rw [show l₁ ++ r :: l₂ = (l₁ ++ [r]) ++ l₂ by simp] at this
        exact this.left_of_append
      have h2 := List.isChain_reverse.mpr (h1.imp (fun a b hab => ov_symm hab) :
        (l₁ ++ [r]).IsChain (fun a b => Ov KA tg b a))
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at h2
      exact h2
    refine side_near hD hK hlam hsig (hcs r (by simp)) hch'
      (fun c hc => hcs c (by simp at hc; simp [hc])) (fun c hc => hmax c (by simp at hc; simp [hc]))
      ?_ c (List.mem_reverse.mpr hc1) y hy
    intro r₂ hr₂ hm₂ c' hc' y' hy'
    refine ihn l₁.length hlen₁ l₁.reverse (by simp) ?_ (fun c hc => hcs c (by simp at hc; simp [hc]))
      r₂ hr₂ hm₂ c' hc' y' hy'
    exact hch'.tail
  · rcases List.mem_cons.mp hc2 with rfl | hc3
    · exact ⟨by have := hy.1; nlinarith [Nat.cast_nonneg (α := ℝ) (tg c)],
        by have := hy.2; nlinarith [Nat.cast_nonneg (α := ℝ) (tg c)]⟩
    · have hch' : (r :: l₂).IsChain (Ov KA tg) := hch.right_of_append
      refine side_near hD hK hlam hsig (hcs r (by simp)) hch'
        (fun c hc => hcs c (by simp [hc])) (fun c hc => hmax c (by simp [hc])) ?_ c hc3 y hy
      intro r₂ hr₂ hm₂ c' hc' y' hy'
      exact ihn l₂.length hlen₂ l₂ rfl hch'.tail (fun c hc => hcs c (by simp [hc])) r₂ hr₂ hm₂ c' hc' y' hy'

theorem lk_symm {cs : List BirthRec} {KA : ℝ} {tg : BirthRec → ℕ} {b c : BirthRec}
    (h : Lk cs KA tg b c) : Lk cs KA tg c b := by
  obtain ⟨h1, h2, x, h3, h4⟩ := h; exact ⟨h2, h1, x, h4, h3⟩

theorem rtg_symm {cs : List BirthRec} {KA : ℝ} {tg : BirthRec → ℕ} {b c : BirthRec}
    (h : Relation.ReflTransGen (Lk cs KA tg) b c) : Relation.ReflTransGen (Lk cs KA tg) c b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head (lk_symm h2) ih

theorem pw_or' {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction h with
  | nil => simp at hx
  | cons hh _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (hh _ hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (hh _ hx')
      · exact ih hx' hy'

theorem conn_rtg {cs : List BirthRec} {KA : ℝ} {tg : BirthRec → ℕ} {b c : BirthRec}
    (h : Conn cs KA tg b c) : Relation.ReflTransGen (Lk cs KA tg) b c := by
  induction h with
  | rel _ _ h => exact Relation.ReflTransGen.single h
  | refl => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact rtg_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem rtg_conn {cs : List BirthRec} {KA : ℝ} {tg : BirthRec → ℕ} {b c : BirthRec}
    (h : Relation.ReflTransGen (Lk cs KA tg) b c) : Conn cs KA tg b c := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ h2 ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ h2)

/-- Along an `Lk`-chain from `b ∈ cs`: every vertex is in `cs` and reachable from `b`. -/
theorem chain_facts {cs : List BirthRec} {KA : ℝ} {tg : BirthRec → ℕ} :
    ∀ (l : List BirthRec) (b : BirthRec), (b :: l).IsChain (Lk cs KA tg) → b ∈ cs →
      ∀ c ∈ b :: l, c ∈ cs ∧ Relation.ReflTransGen (Lk cs KA tg) b c := by
  intro l
  induction l with
  | nil => intro b _ hb c hc; simp at hc; subst hc; exact ⟨hb, Relation.ReflTransGen.refl⟩
  | cons d l ih =>
    intro b hch hb c hc
    have h1 := (List.isChain_cons_cons.mp hch)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨hb, Relation.ReflTransGen.refl⟩
    · obtain ⟨hc1, hc2⟩ := ih d h1.2 h1.1.2.1 c hc'
      exact ⟨hc1, Relation.ReflTransGen.head h1.1 hc2⟩

/-- **H1, pure**: under `DHyp` with `λ ≤ K_A` and `2λ + (15/2)K_A ≤ σ`, every component has diameter
`≤ 4 K_A M_U`. -/
theorem pureCompDiam_of_DHyp {cs : List BirthRec} {KA lam sig : ℝ} {tg : BirthRec → ℕ}
    (hD : DHyp cs lam sig tg) (hlam : 0 ≤ lam) (hlK : lam ≤ KA) (hsig : 2 * lam + 15 / 2 * KA ≤ sig) :
    QRL6B.PureCompDiam cs KA tg := by
  have hK : 0 ≤ KA := hlam.trans hlK
  intro e he y hy
  unfold QPBXTCCls.Reg at hy
  simp only [he, ↓reduceIte] at hy
  obtain ⟨b, hb, b', hb', hGb, hC, hGy⟩ := hy
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen (conn_rtg hC)
  have hf := chain_facts l b hch hb
  obtain ⟨r, hr, hm⟩ := (b :: l).toFinset.exists_max_image tg ⟨b, by simp⟩
  rw [List.mem_toFinset] at hr
  have hm' : ∀ c ∈ b :: l, tg c ≤ tg r := fun c hc => hm c (List.mem_toFinset.mpr hc)
  have hch' : (b :: l).IsChain (Ov KA tg) := hch.imp (fun x z h => h.2.2)
  have hP := path_near hD hK hlam hsig _ (b :: l) rfl hch' (fun c hc => (hf c hc).1) r hr hm'
  have he' := hP b (by simp) e hGb
  have hb'm : b' ∈ b :: l := by rw [← hlast]; exact List.getLast_mem _
  have hy' := hP b' hb'm y hGy
  have hlen := hD.len r (hf r hr).1
  have hM0 : (0 : ℝ) ≤ tg r := Nat.cast_nonneg _
  refine ⟨b, hb, r, (hf r hr).1, hGb, rtg_conn (hf r hr).2, ?_⟩
  rw [abs_le]
  unfold Near at he' hy'
  constructor <;> nlinarith [he'.1, he'.2, hy'.1, hy'.2]

end Pure

/-! ## 2. Physical part: the dichotomy from local admissibility -/

section Phys

theorem near_far {B B' : Iv} {s : ℕ} (hg : s < B.gap B') {z D D' : ℝ} (h1 : Near B D z)
    (h2 : Near B' D' z) : (s : ℝ) < D + D' := by
  obtain ⟨hm, hr, hl, -⟩ := PP.gap_spec B B'
  unfold Near at h1 h2
  by_cases hM : B.Meets B'
  · rw [hm hM] at hg; omega
  · unfold Iv.Meets at hM
    rcases not_and_or.mp hM with h | h
    · have e := hl (by omega)
      have : (s : ℤ) < B.lo - B'.hi - 1 := by omega
      have : (s : ℝ) < (B.lo : ℝ) - B'.hi - 1 := by exact_mod_cast this
      linarith [h1.1, h2.2]
    · have e := hr (by omega)
      have : (s : ℤ) < B'.lo - B.hi - 1 := by omega
      have : (s : ℝ) < (B'.lo : ℝ) - B.hi - 1 := by exact_mod_cast this
      linarith [h1.2, h2.1]

theorem gap_anti {X I J : Iv} (h : I.Sub J) : X.gap J ≤ X.gap I := by
  obtain ⟨hm, hr, hl, -⟩ := PP.gap_spec X J
  obtain ⟨-, hr', hl', -⟩ := PP.gap_spec X I
  have := I.le; have := J.le; have := X.le
  unfold Iv.Sub at h
  by_cases hM : X.Meets J
  · rw [hm hM]; omega
  · unfold Iv.Meets at hM
    rcases not_and_or.mp hM with h' | h'
    · have e := hl (by omega); have e' := hl' (by omega); omega
    · have e := hr (by omega); have e' := hr' (by omega); omega

/-- **Core persistence**: a core holding `I` with tag `≥ t₀` is replaced only by a larger interval
with tag `≥ t₀`, as long as every later record has tag `≥ t₀`. -/
theorem core_persist (a : ℕ → ℕ) (I : Iv) (t₀ : ℕ) :
    ∀ (l : Hist) (x : CC), (∃ P ∈ x.cores, I.Sub P.iv ∧ t₀ ≤ P.tag) → (∀ r ∈ l, t₀ ≤ a r.k) →
      ∃ P ∈ (applyRecs a x l).cores, I.Sub P.iv ∧ t₀ ≤ P.tag := by
  intro l
  induction l with
  | nil => intro x h _; exact h
  | cons r l ih =>
    intro x ⟨P, hP, hIP, ht⟩ hl
    unfold applyRecs
    simp only [List.foldl_cons]
    apply ih
    · by_cases hs : P.iv.Sub r.B
      · refine ⟨⟨r.B, a r.k, r.S⟩, by simp [commitCC], ?_, hl r (by simp)⟩
        exact ⟨le_trans hs.1 hIP.1, le_trans hIP.2 hs.2⟩
      · exact ⟨P, by simp [commitCC, hP, hs], hIP, ht⟩
    · exact fun r' hr' => hl r' (by simp [hr'])

/-- The core born with `b` survives (with a larger interval and tag `≥ a b.k`) at every later clock. -/
theorem core_of_birth {a : ℕ → ℕ} (ha : Monotone a) {H : Hist} (hO : H.Ordered) {b : BirthRec} {t : ℕ}
    (hb : b ∈ H.before t) : ∃ P ∈ (fReg a H t).cores, b.B.Sub P.iv ∧ a b.k ≤ P.tag := by
  have hO' : (H.before t).Ordered := by unfold Hist.Ordered Hist.before; exact hO.filter _
  obtain ⟨l₁, l₂, he⟩ := List.append_of_mem hb
  unfold fReg fRegFrom applyRecs
  rw [he, List.foldl_append, List.foldl_cons]
  have hO'' := hO'
  unfold Hist.Ordered at hO''
  rw [he, List.pairwise_append, List.pairwise_cons] at hO''
  refine core_persist a b.B (a b.k) l₂ _ ⟨⟨b.B, a b.k, b.S⟩, by simp [commitCC], ⟨le_rfl, le_rfl⟩, le_rfl⟩ ?_
  intro r hr
  apply ha
  rcases hO''.2.1.1 r hr with h | h
  · exact h.le
  · exact h.1.le

/-- **The dichotomy at a locally admissible history.** -/
theorem dich_of_ladm {F : FPar} {hard : ℕ → Iv → Bool} {Qi : Iv} {H : Hist} (hL : LAdm F hard Qi H)
    (hmono : Monotone F.a) (hsep : Monotone F.sep) :
    ∀ b ∈ H, ∀ b' ∈ H, b ≠ b' → b.k ≤ b'.k → b.B.Sub b'.B ∨ F.sep (F.a b.k) < b.B.gap b'.B := by
  intro b hb b' hb' hne hk
  rcases hk.lt_or_eq with hlt | heq
  · have hbb : b ∈ H.before b'.k := by simp [Hist.before, hb, hlt]
    obtain ⟨P, hP, hBP, htag⟩ := core_of_birth hmono hL.ordered hbb
    rcases hL.far b' hb' P hP with hs | hg
    · exact Or.inl ⟨le_trans hs.1 hBP.1, le_trans hBP.2 hs.2⟩
    · right
      have h1 := gap_anti (X := b'.B) hBP
      have h2 := hsep htag
      rw [(PP.gap_spec b.B b'.B).2.2.2]
      omega
  · rcases pw_or' hL.sep hb hb' hne with h | h
    · exact Or.inr (h heq)
    · right
      have := h heq.symm
      rw [(PP.gap_spec b.B b'.B).2.2.2, heq]
      exact this

end Phys

/-! ## 3. F3g -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

theorem sep_mono_F3g : Monotone (FPar.ofReg (F3g Crec P q).par).sep := by
  intro s t hst
  show ⌊(F3g Crec P q).par.A * (s : ℝ) ^ (F3g Crec P q).par.p⌋₊ ≤
    ⌊(F3g Crec P q).par.A * (t : ℝ) ^ (F3g Crec P q).par.p⌋₊
  apply Nat.floor_le_floor
  rw [QRYC.F3_Ag]
  have hp := (F3g Crec P q).par.p_gt
  have : (s : ℝ) ^ (F3g Crec P q).par.p ≤ (t : ℝ) ^ (F3g Crec P q).par.p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hst) (by linarith)
  nlinarith

/-- **`DHyp` at F3g** for every sublist of the local history: `λ = 216`, `σ = 10^16`. -/
theorem dhyp_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (cs : List BirthRec)
    (hcs : ∀ b ∈ cs, b ∈ histF (F3g Crec P q) γ L ω j i) :
    DHyp cs 216 (10 ^ 16) (tgF (F3g Crec P q) γ) := by
  have hL := ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3g Crec P q) γ ω L j i)
  have htg : ∀ b, tgF (F3g Crec P q) γ b = QRYC.aFg Crec P q b.k := fun _ => rfl
  refine ⟨?_, ?_⟩
  · intro b hb
    have hH := hcs b hb
    have h := hL.glen b hH
    have hBS := hL.BS b hH
    have e : (FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a b.k) =
        ⌊(F3g Crec P q).par.G * ((QRYC.aFg Crec P q b.k : ℕ) : ℝ)⌋₊ := rfl
    rw [e, QRYC.F3_Gg] at h
    have e2 : ⌊(216 : ℝ) * ((QRYC.aFg Crec P q b.k : ℕ) : ℝ)⌋₊ = 216 * QRYC.aFg Crec P q b.k := by
      rw [show (216 : ℝ) * ((QRYC.aFg Crec P q b.k : ℕ) : ℝ) = ((216 * QRYC.aFg Crec P q b.k : ℕ) : ℝ) by
        push_cast; ring]
      exact Nat.floor_natCast _
    rw [e2] at h
    have hl : (b.S.len : ℤ) = b.S.hi - b.S.lo + 1 := by have := b.S.le; unfold Iv.len; omega
    unfold Iv.Sub at hBS
    have hz : (b.B.hi - b.B.lo : ℤ) ≤ 216 * (QRYC.aFg Crec P q b.k : ℤ) := by
      have : (b.S.len : ℤ) ≤ 216 * (QRYC.aFg Crec P q b.k : ℤ) := by exact_mod_cast h
      omega
    rw [htg]
    have : ((b.B.hi - b.B.lo : ℤ) : ℝ) ≤ ((216 * (QRYC.aFg Crec P q b.k : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hz
    push_cast at this
    exact this
  · intro b hb b' hb' hne htle
    have hH := hcs b hb
    have hH' := hcs b' hb'
    have hk : b.k ≤ b'.k := by
      by_contra hc
      have := I1Geom.a_strictMono (F3g Crec P q).par (show b'.k + 1 < b.k + 1 by omega)
      rw [htg, htg] at htle
      exact absurd htle (by show ¬ (F3g Crec P q).par.a (b.k + 1) ≤ (F3g Crec P q).par.a (b'.k + 1); omega)
    rcases dich_of_ladm hL (I1HistAdm.ofReg_mono _) sep_mono_F3g b hH b' hH' hne hk with hs | hg
    · exact Or.inl hs
    · right
      intro z D D' h1 h2
      have hf := near_far hg h1 h2
      have hsg := QRYC.sep_geg (Crec := Crec) (P := P) (q := q) (QRYC.aFg Crec P q b.k)
        (QRYC.aF_posg (Crec := Crec) b.k)
      have : ((10 ^ 16 * QRYC.aFg Crec P q b.k : ℕ) : ℝ) ≤
          ((FPar.ofReg (F3g Crec P q).par).sep ((FPar.ofReg (F3g Crec P q).par).a b.k) : ℝ) := by
        exact_mod_cast hsg
      rw [htg]
      push_cast at this
      linarith

/-- **H1 at F3g** (`CompDiamStmt`) for every `216 ≤ K_A ≤ (10^16 − 432)·(2/15)`, every cut. -/
theorem compDiam_F3g (hγ : (F3g Crec P q).InRange γ) (cut : CutFam (F3g Crec P q) γ) {KA : ℝ}
    (hK1 : 216 ≤ KA) (hK2 : 15 / 2 * KA + 432 ≤ 10 ^ 16) :
    QRL6B.CompDiamStmt (F3g Crec P q) γ cut KA := by
  intro L ω j i t hf τ _ _
  refine pureCompDiam_of_DHyp (dhyp_F3g hγ hf.1 L j i _ ?_) (by norm_num) hK1 (by linarith)
  intro b hb
  exact (QPClsWin.mem_coresW.mp hb).1

/-- **H1 v2, proved.** -/
theorem h1StmtV2 (P : DisorderLaw) (γ KA : ℝ) : QRL6V2.H1StmtV2 Crec P γ KA := by
  intro hγ hK hKm
  rw [QUConst.cQneed_F3g] at hK
  unfold QRL6V2.KmaxL6 at hKm
  exact compDiam_F3g hγ _ (by linarith) (by linarith)

/-- **L6b v2, proved** (unconditional). -/
theorem l6bStmtV2 (P : DisorderLaw) (γ KA p' : ℝ) : QRL6V2.L6bStmtV2 Crec P γ KA p' :=
  QRL6V2.l6bV2_of_H1 (h1StmtV2 P γ KA)

end F3g

end QRL6V2H
