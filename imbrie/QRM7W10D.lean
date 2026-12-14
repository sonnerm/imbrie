import imbrie.QRM7W10
import imbrie.QRM7W10C
import imbrie.QRL6E
import imbrie.QRM7W10L
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QXFinal3
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin

/-! # QRM7W10D · M7 W10: the charging statement `W10ChargeR` at F3g

`w10_charge_F3g`: `W10ChargeR` for `216 ≤ K_A ≤ 331000`, `0 ≤ p'`. New file; no existing file edited.

Route: pure lemmas (representative of a component, projected closeness, window selection, assembly over
abstract data), the per-copy data from `ShortRow`, `compDiam_F3g` (H1), `piLip`, `projLenR_F3g`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QXFinal3

namespace QRM7

open PX.FH QPBXTCCert QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin

section Pure

/-- A tag-maximal representative of the component of a core. -/
theorem w10d_rep (cs : List BirthRec) (KA : ℝ) (tg : BirthRec → ℕ) :
    ∃ rep : BirthRec → BirthRec, ∀ b ∈ cs, rep b ∈ cs ∧ Conn cs KA tg b (rep b) ∧
      (∀ b'' ∈ cs, Conn cs KA tg b b'' → tg b'' ≤ tg (rep b)) ∧
      ∀ b₂, Conn cs KA tg b b₂ → rep b = rep b₂ := by
  refine ⟨fun b => ((cs.filter fun x => decide (Conn cs KA tg b x)).argmax tg).getD b, ?_⟩
  intro b hb
  have hbf : b ∈ cs.filter (fun x => decide (Conn cs KA tg b x)) :=
    List.mem_filter.mpr ⟨hb, decide_eq_true (Relation.EqvGen.refl _)⟩
  obtain ⟨m, hm⟩ : ∃ m, (cs.filter fun x => decide (Conn cs KA tg b x)).argmax tg = some m := by
    cases h : (cs.filter fun x => decide (Conn cs KA tg b x)).argmax tg with
    | none => rw [List.argmax_eq_none] at h; rw [h] at hbf; simp at hbf
    | some m => exact ⟨m, rfl⟩
  have hmf := List.argmax_mem hm
  obtain ⟨hmc, hmd⟩ := List.mem_filter.mp hmf
  have hmd' : Conn cs KA tg b m := of_decide_eq_true hmd
  simp only [hm, Option.getD_some]
  refine ⟨hmc, hmd', fun b'' hb'' hc => ?_, fun b₂ hb₂ => ?_⟩
  · exact List.le_of_mem_argmax (List.mem_filter.mpr ⟨hb'', decide_eq_true hc⟩) hm
  · have : (cs.filter fun x => decide (Conn cs KA tg b x)) =
        (cs.filter fun x => decide (Conn cs KA tg b₂ x)) := by
      refine List.filter_congr fun x _ => ?_
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb₂) h
      · exact Relation.EqvGen.trans _ _ _ hb₂ h
    rw [this] at hm
    rw [hm]; rfl

/-- Closeness of projections of two sites in `[0, Lm)`. -/
theorem w10d_piclose (f : ℤ → ℕ) (Lm : ℤ)
    (hlip : ∀ x x' : ℤ, 0 ≤ x → x ≤ x' → x' < Lm → f x' ≤ f x + (x' - x).toNat)
    (hmono : ∀ x x' : ℤ, 0 ≤ x → x ≤ x' → x' < Lm → f x ≤ f x')
    {x y : ℤ} (hx0 : 0 ≤ x) (hxL : x < Lm) (hy0 : 0 ≤ y) (hyL : y < Lm) (r : ℝ)
    (h : |((y : ℝ) - x)| ≤ r) : f y ≤ f x + ⌊r⌋₊ ∧ f x ≤ f y + ⌊r⌋₊ := by
  have hn : (y - x).natAbs ≤ ⌊r⌋₊ := by
    apply Nat.le_floor
    have : (((y - x).natAbs : ℕ) : ℝ) = |((y : ℝ) - x)| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [this]; exact h
  rcases le_total x y with hxy | hxy
  · have h1 := hlip x y hx0 hxy hyL
    have h2 := hmono x y hx0 hxy hyL
    omega
  · have h1 := hlip y x hy0 hxy hxL
    have h2 := hmono y x hy0 hxy hxL
    omega

/-- Window selection from pairwise closeness. -/
theorem w10d_window {ι β : Type} (V : Finset ι) (c : ι → β) (pt : ι → ℕ) (W : β → ℕ)
    (H : ∀ v ∈ V, ∀ v₀ ∈ V, c v = c v₀ → pt v ≤ pt v₀ + W (c v) ∧ pt v₀ ≤ pt v + W (c v)) :
    ∃ P0 : β → ℕ, ∀ v ∈ V, P0 (c v) ≤ pt v ∧ pt v ≤ P0 (c v) + 2 * W (c v) := by
  refine ⟨fun u => if h : ∃ v ∈ V, c v = u then pt (Classical.choose h) - W u else 0, ?_⟩
  intro v hv
  have h : ∃ v' ∈ V, c v' = c v := ⟨v, hv, rfl⟩
  simp only [h, dite_true]
  obtain ⟨hv0, hc⟩ := Classical.choose_spec h
  have := H v hv _ hv0 hc.symm
  omega

end Pure


section Assemble

/-- **Assembly over abstract data** (all of the combinatorics of `W10ChargeR`). -/
theorem w10d_assemble {ι : Type} (cs : List BirthRec) (KA T0 p' : ℝ) (tg : BirthRec → ℕ)
    (hKA : 0 ≤ KA) (hT0 : 0 ≤ T0) (hp' : 0 ≤ p')
    (hdiam : QRL6B.PureCompDiam cs KA tg) (f : ℤ → ℕ) (Lm : ℤ)
    (hlip : ∀ x x' : ℤ, 0 ≤ x → x ≤ x' → x' < Lm → f x' ≤ f x + (x' - x).toNat)
    (hmono : ∀ x x' : ℤ, 0 ≤ x → x ≤ x' → x' < Lm → f x ≤ f x')
    (V : Finset ι) (gr : ι → ℕ) (Site : ι → ℤ → Prop)
    (hdata : ∀ v ∈ V, ∃ b ∈ cs, ∃ b' ∈ cs, ∃ e : ℤ, 0 ≤ e ∧ e < Lm ∧ Site v e ∧ Gd KA tg b e ∧
      Conn cs KA tg b b' ∧ (gr v : ℝ) ≤ T0 * (tg b' : ℝ) ^ p' ∧
      ∃ z₁ z₂ : ℤ, Site v z₁ ∧ Site v z₂ ∧ f z₁ + (gr v + 3) / 4 ≤ f z₂) :
    ∃ (U : Finset BirthRec) (c : ι → BirthRec) (pt : ι → ℕ) (P0 : BirthRec → ℕ),
      (∀ u ∈ U, u ∈ cs) ∧ (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → ¬ Conn cs KA tg u u') ∧
      ∀ v ∈ V, c v ∈ U ∧ P0 (c v) ≤ pt v ∧ pt v ≤ P0 (c v) + ⌈8 * KA⌉₊ * tg (c v) ∧
        (gr v : ℝ) ≤ T0 * (tg (c v) : ℝ) ^ p' ∧
        ∃ a a' : ℕ, a ≤ pt v ∧ pt v ≤ a' ∧ (gr v + 3) / 4 ≤ a' - a ∧ ∀ u, a ≤ u → u ≤ a' →
          ∃ x₁ x₂ : ℤ, Site v x₁ ∧ Site v x₂ ∧ f x₁ ≤ u ∧ u ≤ f x₂ := by
  have : Nonempty BirthRec := ⟨QRL6B.chainCore 0⟩
  have : Nonempty ℤ := ⟨0⟩
  choose! bv hbv bv' hbv' ev he0 heL hsite hgd hconn hgr z₁ z₂ hz1 hz2 hz using hdata
  obtain ⟨rep, hrep⟩ := w10d_rep cs KA tg
  have hcs : ∀ v ∈ V, rep (bv v) ∈ cs := fun v hv => (hrep _ (hbv v hv)).1
  have hcc : ∀ v ∈ V, Conn cs KA tg (bv v) (rep (bv v)) := fun v hv => (hrep _ (hbv v hv)).2.1
  have hclose : ∀ v ∈ V, ∀ v₀ ∈ V, rep (bv v) = rep (bv v₀) →
      |((ev v : ℝ) - ev v₀)| ≤ 4 * KA * (tg (rep (bv v)) : ℝ) := by
    intro v hv v₀ hv₀ hc
    have hcon : Conn cs KA tg (bv v₀) (bv v) :=
      Relation.EqvGen.trans _ _ _ (hcc v₀ hv₀)
        (Relation.EqvGen.trans _ _ _ (by rw [← hc]; exact Relation.EqvGen.refl _)
          (Relation.EqvGen.symm _ _ (hcc v hv)))
    have hReg : ev v ∈ QPBXTCCls.Reg cs KA tg (ev v₀) := by
      unfold QPBXTCCls.Reg
      have hin : InG cs KA tg (ev v₀) := ⟨bv v₀, hbv v₀ hv₀, hgd v₀ hv₀⟩
      simp only [hin, ↓reduceIte]
      exact ⟨bv v₀, hbv v₀ hv₀, bv v, hbv v hv, hgd v₀ hv₀, hcon, hgd v hv⟩
    obtain ⟨b₁, hb₁, b₁', hb₁', hG1, hC1, hd⟩ := hdiam (ev v₀) ⟨bv v₀, hbv v₀ hv₀, hgd v₀ hv₀⟩ (ev v) hReg
    have hlk : Conn cs KA tg (bv v₀) b₁ :=
      Relation.EqvGen.rel _ _ ⟨hbv v₀ hv₀, hb₁, ev v₀, hgd v₀ hv₀, hG1⟩
    have hC2 : Conn cs KA tg (bv v₀) b₁' := Relation.EqvGen.trans _ _ _ hlk hC1
    have htg : tg b₁' ≤ tg (rep (bv v₀)) := (hrep _ (hbv v₀ hv₀)).2.2.1 b₁' hb₁' hC2
    rw [hc]
    have h1 : (tg b₁' : ℝ) ≤ tg (rep (bv v₀)) := by exact_mod_cast htg
    have h2 : (0 : ℝ) ≤ 4 * KA := by linarith
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  obtain ⟨P0, hP0⟩ := w10d_window V (fun v => rep (bv v)) (fun v => f (ev v))
    (fun u => ⌊4 * KA * (tg u : ℝ)⌋₊) (by
      intro v hv v₀ hv₀ hc
      have h1 := w10d_piclose f Lm hlip hmono (he0 v₀ hv₀) (heL v₀ hv₀) (he0 v hv) (heL v hv) _
        (hclose v hv v₀ hv₀ hc)
      exact ⟨h1.1, h1.2⟩)
  refine ⟨V.image fun v => rep (bv v), fun v => rep (bv v), fun v => f (ev v), P0, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact hcs v hv
  · intro u hu u' hu' hne hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hu'
    have hcon : Conn cs KA tg (bv v) (bv v') :=
      Relation.EqvGen.trans _ _ _ (hcc v hv)
        (Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ (hcc v' hv')))
    exact hne ((hrep _ (hbv v hv)).2.2.2 _ hcon)
  · intro v hv
    refine ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, (hP0 v hv).1, ?_, ?_, ?_⟩
    · have h2 := (hP0 v hv).2
      have h3 : 2 * ⌊4 * KA * (tg (rep (bv v)) : ℝ)⌋₊ ≤ ⌈8 * KA⌉₊ * tg (rep (bv v)) := by
        have a1 : (⌊4 * KA * (tg (rep (bv v)) : ℝ)⌋₊ : ℝ) ≤ 4 * KA * (tg (rep (bv v)) : ℝ) :=
          Nat.floor_le (by positivity)
        have a2 : 8 * KA ≤ (⌈8 * KA⌉₊ : ℝ) := Nat.le_ceil _
        have a3 : (0 : ℝ) ≤ (tg (rep (bv v)) : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right a2 a3
        have : ((2 * ⌊4 * KA * (tg (rep (bv v)) : ℝ)⌋₊ : ℕ) : ℝ) ≤
            ((⌈8 * KA⌉₊ * tg (rep (bv v)) : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      beta_reduce at h2 ⊢
      omega
    · have h1 : tg (bv' v) ≤ tg (rep (bv v)) := (hrep _ (hbv v hv)).2.2.1 _ (hbv' v hv) (hconn v hv)
      have h2 : ((tg (bv' v) : ℕ) : ℝ) ^ p' ≤ ((tg (rep (bv v)) : ℕ) : ℝ) ^ p' :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h1) hp'
      exact le_trans (hgr v hv) (mul_le_mul_of_nonneg_left h2 hT0)
    · have hzz := hz v hv
      refine ⟨min (f (z₁ v)) (f (ev v)), max (f (z₂ v)) (f (ev v)), min_le_right _ _, le_max_right _ _,
        by omega, fun u hu1 hu2 => ?_⟩
      refine ⟨if f (z₁ v) ≤ f (ev v) then z₁ v else ev v, if f (ev v) ≤ f (z₂ v) then z₂ v else ev v,
        ?_, ?_, ?_, ?_⟩
      · split_ifs
        · exact hz1 v hv
        · exact hsite v hv
      · split_ifs
        · exact hz2 v hv
        · exact hsite v hv
      · by_cases h : f (z₁ v) ≤ f (ev v)
        · simp only [h, ↓reduceIte]; rw [min_eq_left h] at hu1; exact hu1
        · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega)] at hu1; omega
      · by_cases h : f (ev v) ≤ f (z₂ v)
        · simp only [h, ↓reduceIte]; rw [max_eq_left h] at hu2; exact hu2
        · simp only [h, ↓reduceIte]; rw [max_eq_right (by omega)] at hu2; omega

end Assemble


section Data
variable {L : ℕ}

/-- The data of a short node of `clsNW`. -/
theorem w10d_short_data {H : List BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)}
    {zs ps : Prop} {pr : ClsPar} {tg : BirthRec → ℕ} {σ : SInfo L}
    (htl : ∀ x ∈ tl, x.2.I ∈ x.1.wins ∧ ∀ s ∈ act x.2, 0 ≤ s ∧ s < (L : ℤ))
    (h : clsNW H rt tl (rowsAt tl σ) zs ps pr tg σ = some .short) :
    ∃ b ∈ coresW H rt tl, ∃ b' ∈ coresW H rt tl, ∃ e : ℤ, 0 ≤ e ∧ e < (L : ℤ) ∧ FootN σ e ∧
      Gd pr.KA tg b e ∧ Conn (coresW H rt tl) pr.KA tg b b' ∧
      (σ.grade : ℝ) ≤ pr.T0 * (tg b' : ℝ) ^ pr.p' := by
  have hex : ∃ r ∈ rowsAt tl σ, ShortRow (coresW H rt tl) pr.KA pr.T0 pr.p' tg σ.grade r := by
    unfold clsNW at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;> first | exact h6 | (exfalso; simp at h)
  obtain ⟨r, hr, hact, s, b, hb, b', hb', hG, hC, hle⟩ := hex
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxt, hxσ⟩ := List.mem_filter.mp hx
  have hxσ' : x.1 = σ := of_decide_eq_true hxσ
  obtain ⟨hI, hL⟩ := htl x hxt
  have hm := endS_mem hact s
  obtain ⟨h0, hLt⟩ := hL _ hm
  refine ⟨b, hb, b', hb', endS x.2 s, h0, hLt, ?_, hG, hC, hle⟩
  rw [← hxσ']
  exact ⟨x.2.I, hI, act_inIv hm⟩

end Data

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`W10ChargeR` at F3g.** -/
theorem w10_charge_F3g {P : DisorderLaw} {γ KA p' : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (hK1 : 216 ≤ KA) (hK2 : KA ≤ 331000) (hp0 : 0 ≤ p') :
    W10ChargeR (Crec := Crec) P γ KA p' := by
  intro L ω j i t hf τ hτ hne
  have hdiam := (QRL6V2H.compDiam_F3g hγ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) hK1
    (by linarith)) L ω j i t hf τ hτ hne
  have hKA : 0 ≤ KA := by linarith
  have hT0 : 0 ≤ max 1 (192 * KA) := le_trans zero_le_one (le_max_left _ _)
  have htl : ∀ x ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ,
      x.2.I ∈ x.1.wins ∧ ∀ s ∈ act x.2, 0 ≤ s ∧ s < (L : ℤ) :=
    fun x hx => ⟨(QRL6E.peTagF_facts ω τ hx).1, (QRL6E.peTagF_facts ω τ hx).2.1⟩
  have hpl := projLenR_F3g (Crec := Crec) P hγ L ω j i t hf τ hτ hne
  obtain ⟨U, c, pt, P0, h1, h2, h3⟩ := w10d_assemble
    (csW (F3g Crec P QUConst.qStar) γ ω j i τ) KA (max 1 (192 * KA)) p'
    (tgF (F3g Crec P QUConst.qStar) γ) hKA hT0 hp0 hdiam
    (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
      (repF (F3g Crec P QUConst.qStar) γ L ω j i)) (L : ℤ)
    (fun x x' h0 hxx hL => piLip L (St (F3g Crec P QUConst.qStar) γ ω L j) _ x x' h0 hxx hL)
    (fun x x' h0 hxx hL => QRL6E.pePi_mono _ _ hxx (le_trans h0 hxx) hL)
    (clsSet (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
      (effF (i := i) (t := t) (QPBXY.kTg Crec)
        (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
          (psProj (F3g Crec P QUConst.qStar) γ)) τ) .short)
    (fun v => ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade)
    (fun v x => FootN ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1 x) (by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      change effC (QPBXY.kTg Crec) _ _ = some .short at h
      obtain ⟨-, hn0, hcl⟩ := (effC_some_iff (QPBXY.kTg Crec) (by decide)).mp h
      have hs := w10_clsNW_short hcl
      have hg : 144 < ((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade := by
        have : (QPBXY.kTg Crec).n0 = 144 := rfl
        omega
      obtain ⟨b, hb, b', hb', e, he0, heL, hfe, hgd, hcn, hgr⟩ := w10d_short_data htl hcl
      obtain ⟨z₁, z₂, hz1, hz2, hzz⟩ := hpl _ (List.get_mem _ _) hs.1 hs.2 hg
      refine ⟨b, hb, b', hb', e, he0, heL, hfe, hgd, hcn, hgr, z₁, z₂, hz1, hz2, ?_⟩
      have : (((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade + 4 - 1) / 4 =
          (((tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ).get v).1.grade + 3) / 4 := by omega
      rw [this] at hzz
      exact hzz)
  exact ⟨U, c, pt, P0, h1, h2, h3⟩

end Main

end QRM7
