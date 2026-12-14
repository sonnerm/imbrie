import imbrie.QRCIO1
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin

/-! # QRM7 · M7: the Y budget clauses `ClsBudgetsW` on the mixed route, at the projected prebirth oracle

Round of 2026-12-09, item M7. Log: `QR_M7_log.md`; work order: `QRM7_workorder.md`. New file; no existing
file edited.

**§1 The projected prebirth oracle `psProj` (defined).** CP2-B §6 / manuscript (57): a node `h` is erased
when `t_h ≤ b(P)` and `π I_h` meets the projected strip `W_P = [inf π P − H_c, sup π P + H_c]`. Here `π`
contracts the repeated root cells `O = rep` of the root's actual tree (`QUY1Frontier.rep`, the set of
CP2-B §1.2), in root cells of the partition at the selection (`QUY1Tree.rootCell`), so a root cell `c` has
projected coordinate `#{c' < c, c' ∉ O}` (`projC`); `H_c = 1` normalized is `s` cells. The clock test is
Lean's `PrebN` one (`σ.clock ≤ b.k`), so physical prebirth implies projected prebirth (`prebN_prebProjN`)
and at `ps = psProj` the prebirth class is exactly `psProj` minus the root (`clsW_psProj_preb_iff`).

**§2 Monotonicity in the oracles (proved).** The thin, `P_*` and short classes shrink when `ps` or `zs`
grows, the zero-span class shrinks when `ps` grows; so the corresponding budget clauses transfer upward
(`budThinR_anti`, `budPstarR_anti`, `budShortR_anti`, `budZspanR_anti_ps`). The prebirth clause transfers
downward (`QRCI.budPrebR_mono`); its weakest instance is `ps = ⊥` (`budPrebR_bot`).

**§3 A free-anchor ply certificate (proved).** Any set of copies of grade `≤ X₀` has a `PlyCert` with
`B n ≥ X₀ + (2/P₀) Σ grade` (`plyFree`): one master anchor of cap `X₀` takes the first `P₀` copies of every
dyadic bin, the rest go in groups of `P₀` to anchors of cap `2^{b+1}`. So a ply clause follows from a
total-grade bound (`budR_ply_of_sum`): at `kT`, prebirth needs `Σ ≤ 3.588·135 n ≈ 484 n` (with `X₀ = n`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin

/-! ## 1. The projected prebirth oracle -/

section Pure
variable {L : ℕ}

/-- **Projected coordinate of a root cell**: the number of non-repeated cells below it. Each connected
run of repeated cells collapses to one point; off `O` the map is an isometry. -/
def projC (O : Finset ℕ) (c : ℕ) : ℕ := ((Finset.range c).filter fun c' => c' ∉ O).card

/-- Projected coordinate of a site, through the root cell map `ρ`. -/
def piS (ρ : ℕ → ℕ) (O : Finset ℕ) (x : ℤ) : ℕ := projC O (ρ x.toNat)

/-- **Projected prebirth (57)**: some birth of the history, not before the node's clock, whose cell sites
have projected coordinate within `Hc` (cells) of the node's projected footprint hull, i.e. the projected
hull `[π x₁, π x₂]` of the footprint meets the strip `[π y − Hc, π y + Hc]` of a cell site `y`. -/
def PrebProjN (ρ : ℕ → ℕ) (O : Finset ℕ) (Hc : ℕ) (H : List PX.FH.BirthRec) (σ : SInfo L) : Prop :=
  ∃ b ∈ H, σ.clock ≤ b.k ∧ ∃ x₁ x₂ y, FootN σ x₁ ∧ FootN σ x₂ ∧ InCell b y ∧
    piS ρ O x₁ ≤ piS ρ O y + Hc ∧ piS ρ O y ≤ piS ρ O x₂ + Hc

/-- **Physical prebirth implies projected prebirth.** -/
theorem prebN_prebProjN {ρ : ℕ → ℕ} {O : Finset ℕ} {Hc : ℕ} {H : List PX.FH.BirthRec} {σ : SInfo L}
    (h : PrebN H σ) : PrebProjN ρ O Hc H σ := by
  obtain ⟨b, hb, hk, x, hx, hc⟩ := h
  exact ⟨b, hb, hk, x, x, x, hx, hx, hc, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- The projection is monotone. -/
theorem projC_mono (O : Finset ℕ) {c c' : ℕ} (h : c ≤ c') : projC O c ≤ projC O c' := by
  unfold projC
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

/-- With no repeated cells the projection is the identity. -/
theorem projC_empty (c : ℕ) : projC ∅ c = c := by
  simp [projC]

end Pure

section Family
variable (F : RuleFam) (γ : ℝ)

/-- The repeated root cells of the root's actual tree (CP2-B §1.2's `O`). -/
abbrev repF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : Finset ℕ :=
  QUY1Frontier.rep (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
    (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))

/-- **The projected prebirth oracle `psProj`** (CP2-B §6, manuscript (57), L5453): projected footprint
meets the projected strip, of half-width `H_c = 1` (= `s` root cells), of a birth not before the node's
clock. Computable from the run (unlike `zs`): the root tree, its root cells and the local history. -/
def psProj : ZsO F γ := fun L ω j i _ _ σ =>
  PrebProjN (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) (F.P γ).s (histF F γ L ω j i) σ

variable {F γ}

/-- **At `ps = psProj` the prebirth class is the projected test** (minus the root). -/
theorem clsW_psProj_preb_iff {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) (σ : SInfo L) :
    clsW F γ pr zs (psProj F γ) L ω j i t τ σ = some .preb ↔
      rootInfo τ ≠ some σ ∧ psProj F γ L ω j i t τ σ := by
  have hiff : (PrebN (histF F γ L ω j i) σ ∨ psProj F γ L ω j i t τ σ) ↔ psProj F γ L ω j i t τ σ :=
    ⟨fun h => h.elim prebN_prebProjN id, Or.inr⟩
  unfold clsW clsNW
  by_cases hr : rootInfo τ = some σ
  · simp [hr]
  · by_cases hp : psProj F γ L ω j i t τ σ
    · simp [hr, hp]
    · have hn : ¬ (PrebN (histF F γ L ω j i) σ ∨ psProj F γ L ω j i t τ σ) := fun h => hp (hiff.mp h)
      rw [iff_false_intro (fun h : _ ∧ _ => hp h.2)]
      simp only [hr, hn, ↓reduceIte]
      split_ifs <;> simp

end Family

/-! ## 2. Monotonicity in the oracles -/

section Mono

/-- Pointwise implication of oracles. -/
def ZsLe {F : RuleFam} {γ : ℝ} (a b : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (τ : CLEx L) (σ : SInfo L), a L ω j i t τ σ → b L ω j i t τ σ

variable {L : ℕ} {H : List PX.FH.BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)}
  {rs : List KRow} {pr : ClsPar} {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}

/-- **The late classes shrink as the oracles grow** (pure): thin, `P_*`, short. -/
theorem clsNW_anti {zs ps zs' ps' : Prop} (hp : ps → ps') (hz : zs → zs') {d : Del}
    (hd : d = .thin ∨ d = .pstar ∨ d = .short) (h : clsNW H rt tl rs zs' ps' pr tg σ = some d) :
    clsNW H rt tl rs zs ps pr tg σ = some d := by
  unfold clsNW at h ⊢
  rcases hd with rfl | rfl | rfl <;>
  · split_ifs at h ⊢ <;> first | rfl | (exfalso; tauto)

/-- **The zero-span class shrinks as `ps` grows** (pure). -/
theorem clsNW_zspan_anti {zs ps ps' : Prop} (hp : ps → ps')
    (h : clsNW H rt tl rs zs ps' pr tg σ = some .zspan) : clsNW H rt tl rs zs ps pr tg σ = some .zspan := by
  unfold clsNW at h ⊢
  split_ifs at h ⊢ <;> first | rfl | (exfalso; tauto)

theorem effC_some_iff (k : YConsts) {c : Option Del} {d : Del} (hd : d ≠ .small) :
    effC k c σ = some d ↔ σ.grade ≠ 0 ∧ ¬ σ.grade ≤ k.n0 ∧ c = some d := by
  unfold effC
  split_ifs with h0 h1 h2
  · simp [h0]
  · simp only [Option.some.injEq, h1, not_true_eq_false, false_and, and_false, iff_false]
    exact fun h => hd h.symm
  · simp only [h1, not_false_eq_true, true_and, false_iff]
    rintro ⟨-, hc⟩; exact hd (Option.some.inj (hc.symm.trans h2))
  · simp [h0, h1]

end Mono

section MonoF
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts} {pr : ClsPar}

theorem clsSet_anti {zs ps zs' ps' : ZsO F γ} (hp : ZsLe ps ps') (hz : ZsLe zs zs') {d : Del}
    (hd : d = .thin ∨ d = .pstar ∨ d = .short) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L) :
    clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr zs' ps') τ) d ⊆
      clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr zs ps) τ) d := by
  have hns : d ≠ .small := by rcases hd with rfl | rfl | rfl <;> decide
  intro x hx
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [effC_some_iff k hns] at hx ⊢
  exact ⟨hx.1, hx.2.1, clsNW_anti (hp L ω j i t τ _) (hz L ω j i t τ _) hd hx.2.2⟩

/-- Transport of a ply guard along a subset. -/
def plySub {ι : Type} {S S' : Finset ι} {c : ι → ℕ} {P0 : ℕ} {B n : ℝ} (h : S' ⊆ S)
    (Y : PlyCert S c P0 B n) : PlyCert S' c P0 B n :=
  plyComap Y S' c id Function.injective_id (fun _ hi => h hi) (fun _ _ => rfl)

/-- **Thin transfers upward in both oracles.** -/
theorem budThinR_anti {zs ps zs' ps' : ZsO F γ} (hp : ZsLe ps ps') (hz : ZsLe zs zs')
    (h : BudThinR F γ cut k (clsW F γ pr zs ps)) : BudThinR F γ cut k (clsW F γ pr zs' ps') := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Y⟩ := h L ω j i t hf τ hτ hne
  exact ⟨plySub (clsSet_anti hp hz (Or.inl rfl) τ) Y⟩

/-- **`P_*` transfers upward in both oracles.** -/
theorem budPstarR_anti {zs ps zs' ps' : ZsO F γ} (hp : ZsLe ps ps') (hz : ZsLe zs zs')
    (h : BudPstarR F γ cut k (clsW F γ pr zs ps)) : BudPstarR F γ cut k (clsW F γ pr zs' ps') := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Y⟩ := h L ω j i t hf τ hτ hne
  exact ⟨plySub (clsSet_anti hp hz (Or.inr (Or.inl rfl)) τ) Y⟩

/-- **Short transfers upward in both oracles.** -/
theorem budShortR_anti {zs ps zs' ps' : ZsO F γ} (hp : ZsLe ps ps') (hz : ZsLe zs zs')
    (h : BudShortR F γ cut k (clsW F γ pr zs ps)) : BudShortR F γ cut k (clsW F γ pr zs' ps') := by
  intro L ω j i t hf τ hτ hne
  refine le_trans ?_ (h L ω j i t hf τ hτ hne)
  exact Finset.sum_le_sum_of_subset_of_nonneg (clsSet_anti hp hz (Or.inr (Or.inr rfl)) τ)
    fun _ _ _ => Nat.cast_nonneg _

/-- **Zero span transfers upward in `ps`.** -/
theorem budZspanR_anti_ps {zs ps ps' : ZsO F γ} (hp : ZsLe ps ps')
    (h : BudZspanR F γ cut k (clsW F γ pr zs ps)) : BudZspanR F γ cut k (clsW F γ pr zs ps') := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Y⟩ := h L ω j i t hf τ hτ hne
  refine ⟨plySub (fun x hx => ?_) Y⟩
  simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [effC_some_iff k (by decide)] at hx ⊢
  exact ⟨hx.1, hx.2.1, clsNW_zspan_anti (hp L ω j i t τ _) hx.2.2⟩

/-- **The prebirth clause at any oracle gives it at `ps = ⊥`** (its weakest instance: physical prebirth
only). So a refutation at `ps = ⊥` refutes every `ps`. -/
theorem budPrebR_bot {zs ps : ZsO F γ} (h : BudPrebR F γ cut k (clsW F γ pr zs ps)) :
    BudPrebR F γ cut k (clsW F γ pr zs (QRYC.zsNone F γ)) :=
  QRCI.budPrebR_mono (fun _ _ _ _ _ _ _ h => h.elim) h

/-- **Refutation shape at `ps = ⊥`**: one surviving term of one capped shell whose PHYSICAL-prebirth copies
(class `preb` at `ps = ⊥`) have total grade above `4P₀(2C_AC_G) n` refutes the prebirth clause at EVERY
oracle `ps` (the Fable check of the log, §2: not expected to occur, see there). -/
theorem not_budPrebR_of_heavyBot {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    (hheavy : 4 * k.P0 * (2 * k.CA * k.CG * grade F γ ω L j i) <
      ∑ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ)
          (effF (i := i) (t := t) k (clsW F γ pr zs (QRYC.zsNone F γ)) τ) .preb,
        (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ)) (ps : ZsO F γ) :
    ¬ BudPrebR F γ cut k (clsW F γ pr zs ps) := fun h =>
  absurd (QRCI.preb_grade_sum_le (budPrebR_bot h) hf hτ hne) (not_le.mpr hheavy)

/-- `psProj` contains physical prebirth, so `ps = ⊥ ≤ psProj`. -/
theorem zsLe_bot (ps : ZsO F γ) : ZsLe (QRYC.zsNone F γ) ps := fun _ _ _ _ _ _ _ h => h.elim

end MonoF

/-! ## 3. A free-anchor ply certificate -/

section Free
variable {ι : Type} (S : Finset ι) (c : ι → ℕ) (P0 : ℕ)

/-- The dyadic bin of a copy. -/
def bin (i : ι) : ℕ := Nat.log 2 (c i)

/-- The copies of `S` in bin `b`. -/
def binSet (b : ℕ) : Finset ι := S.filter fun i => bin c i = b

/-- The rank of a copy inside its bin (for a fixed well order of `ι`). -/
def rk (i : ι) : ℕ := ((binSet S c (bin c i)).filter fun i' => WellOrderingRel i' i).card

/-- The anchor of a copy: the master anchor `none` for the first `P₀` copies of a bin, else the group
`(bin, rank / P₀)`. -/
def ancF (i : ι) : Option (ℕ × ℕ) :=
  if rk S c i / P0 = 0 then none else some (bin c i, rk S c i / P0)

variable {S c}

theorem rk_lt {i : ι} (hi : i ∈ S) : rk S c i < (binSet S c (bin c i)).card := by
  unfold rk
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have hm : i ∈ binSet S c (bin c i) := Finset.mem_filter.mpr ⟨hi, rfl⟩
  exact (irrefl_of WellOrderingRel i) (Finset.mem_filter.mp (h hm)).2

/-- **Ranks are injective inside a bin.** -/
theorem rk_inj {i i' : ι} (hi : i ∈ S) (hi' : i' ∈ S) (hb : bin c i = bin c i')
    (hr : rk S c i = rk S c i') : i = i' := by
  by_contra hne
  have key : ∀ {a a' : ι}, a ∈ S → a' ∈ S → bin c a = bin c a' → WellOrderingRel a a' →
      rk S c a < rk S c a' := by
    intro a a' ha ha' hab hlt
    unfold rk
    rw [hab]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, trans_of WellOrderingRel hx.2 hlt⟩
    · have hm : a ∈ (binSet S c (bin c a')).filter fun x => WellOrderingRel x a' :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, hab⟩, hlt⟩
      exact (irrefl_of WellOrderingRel a) (Finset.mem_filter.mp (h hm)).2
  rcases trichotomous_of WellOrderingRel i i' with h | h | h
  · exact absurd hr (key hi hi' hb h).ne
  · exact hne h
  · exact absurd hr (key hi' hi hb.symm h).ne'

/-- At most `P₀` copies of one bin have ranks in a window of `P₀` consecutive values. -/
theorem card_rk_window (hP : 1 ≤ P0) (b q : ℕ) :
    (S.filter fun i => bin c i = b ∧ rk S c i / P0 = q).card ≤ P0 := by
  have hsub : ((S.filter fun i => bin c i = b ∧ rk S c i / P0 = q).image (rk S c)) ⊆
      Finset.Ico (q * P0) (q * P0 + P0) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have h2 := (Finset.mem_filter.mp hi).2.2
    simp only [Finset.mem_Ico]
    constructor
    · rw [← h2]; exact Nat.div_mul_le_self _ _
    · have := Nat.lt_div_mul_add (a := rk S c i) (by omega : 0 < P0)
      rw [h2] at this; exact this
  rw [← Finset.card_image_of_injOn (f := rk S c)]
  · exact (Finset.card_le_card hsub).trans (by simp)
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact rk_inj hx.1 hy.1 (hx.2.1.trans hy.2.1.symm) hxy

/-- **The free-anchor ply certificate.** Copies of grade in `[1, X₀]`; one master anchor of cap `X₀`, and
for every bin `b` the groups `q ≥ 1` of `P₀` copies at anchors of cap `2^{b+1}`. Cost
`≤ X₀ + (2/P₀) Σ grade`. -/
def plyFree (hP : 1 ≤ P0) (X0 B n : ℝ) (hX0 : 0 ≤ X0) (hc1 : ∀ i ∈ S, 1 ≤ c i)
    (hcX : ∀ i ∈ S, (c i : ℝ) ≤ X0)
    (hB : X0 + 2 / P0 * ∑ i ∈ S, (c i : ℝ) ≤ B * n) : PlyCert S c P0 B n where
  α := Option (ℕ × ℕ)
  A := insert none (S.image (ancF S c P0))
  anc := ancF S c P0
  X := fun a => match a with
    | none => X0
    | some (b, _) => (2 : ℝ) ^ (b + 1)
  mem := fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  cap := fun i hi => by
    unfold ancF
    split_ifs
    · exact hcX i hi
    · show (c i : ℝ) ≤ (2 : ℝ) ^ (bin c i + 1)
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (c i)
      exact_mod_cast this.le
  X_nonneg := fun a _ => by
    rcases a with _ | ⟨b, q⟩
    · exact hX0
    · positivity
  ply := fun a _ k => by
    rcases a with _ | ⟨b, q⟩
    · refine le_trans (Finset.card_le_card ?_) (card_rk_window (S := S) (c := c) P0 hP k 0)
      intro i hi
      obtain ⟨h1, h2, h3⟩ : i ∈ S ∧ ancF S c P0 i = none ∧ Nat.log 2 (c i) = k := by
        simpa only [Finset.mem_filter] using hi
      refine Finset.mem_filter.mpr ⟨h1, h3, ?_⟩
      unfold ancF at h2
      split_ifs at h2 with h
      · exact h
    · refine le_trans (Finset.card_le_card ?_) (card_rk_window (S := S) (c := c) P0 hP b q)
      intro i hi
      obtain ⟨h1, h2, -⟩ : i ∈ S ∧ ancF S c P0 i = some (b, q) ∧ Nat.log 2 (c i) = k := by
        simpa only [Finset.mem_filter] using hi
      unfold ancF at h2
      split_ifs at h2 with h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h2
        exact Finset.mem_filter.mpr ⟨h1, h2.1, h2.2⟩
  budget := by
    have hPr : (0 : ℝ) < P0 := by exact_mod_cast hP
    -- the group anchors used
    set G := (S.image (ancF S c P0)).filter (· ≠ none) with hG
    have hsplit : insert none (S.image (ancF S c P0)) ⊆ insert none G := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_insert_self _ _
      · by_cases hn : a = none
        · rw [hn]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha, hn⟩)
    have hnG : none ∉ G := by simp [hG]
    -- each group anchor `(b, q)`, `q ≥ 1`, has `q P₀ ≤ rank < N_b`, so `q ≤ N_b / P₀`
    let Xf : Option (ℕ × ℕ) → ℝ := fun a => match a with
      | none => X0
      | some (b, _) => (2 : ℝ) ^ (b + 1)
    have hXf0 : ∀ a, 0 ≤ Xf a := fun a => by
      rcases a with _ | ⟨b, q⟩
      · exact hX0
      · show (0 : ℝ) ≤ 2 ^ (b + 1); positivity
    have hGsub : G ⊆ ((S.image (bin c)).sigma fun b => Finset.Icc 1 ((binSet S c b).card / P0)).image
        fun p => some (p.1, p.2) := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha1
      unfold ancF at ha2 ⊢
      split_ifs with h
      · exact absurd (by simp [h]) ha2
      · refine Finset.mem_image.mpr ⟨⟨bin c i, rk S c i / P0⟩, ?_, rfl⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, ?_⟩
        simp only [Finset.mem_Icc]
        exact ⟨Nat.one_le_iff_ne_zero.mpr h, Nat.div_le_div_right (rk_lt hi).le⟩
    have hsumG : ∑ a ∈ G, Xf a ≤ ∑ b ∈ S.image (bin c),
        (((binSet S c b).card / P0 : ℕ) : ℝ) * (2 : ℝ) ^ (b + 1) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hGsub fun a _ _ => hXf0 a).trans ?_
      refine (Finset.sum_image_le_of_nonneg fun a _ => hXf0 a).trans ?_
      rw [Finset.sum_sigma]
      refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Xf]
      simp
    -- `(N_b / P₀) 2^{b+1} ≤ (2/P₀) N_b 2^b ≤ (2/P₀) Σ_{bin b} c`
    have hbin : ∀ b, (((binSet S c b).card / P0 : ℕ) : ℝ) * (2 : ℝ) ^ (b + 1) ≤
        2 / P0 * ∑ i ∈ binSet S c b, (c i : ℝ) := by
      intro b
      have h1 : (((binSet S c b).card / P0 : ℕ) : ℝ) ≤ ((binSet S c b).card : ℝ) / P0 := by
        rw [le_div_iff₀ hPr]
        exact_mod_cast Nat.div_mul_le_self _ _
      have h2 : ((binSet S c b).card : ℝ) * 2 ^ b ≤ ∑ i ∈ binSet S c b, (c i : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hiS, hb⟩ := Finset.mem_filter.mp hi
        rw [← hb]
        exact_mod_cast Nat.pow_log_le_self 2 (by have := hc1 i hiS; omega)
      calc (((binSet S c b).card / P0 : ℕ) : ℝ) * (2 : ℝ) ^ (b + 1)
          ≤ ((binSet S c b).card : ℝ) / P0 * (2 * 2 ^ b) := by
            rw [pow_succ, mul_comm (2 ^ b) 2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 / P0 * (((binSet S c b).card : ℝ) * 2 ^ b) := by ring
        _ ≤ 2 / P0 * ∑ i ∈ binSet S c b, (c i : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hfib : ∑ b ∈ S.image (bin c), ∑ i ∈ binSet S c b, (c i : ℝ) = ∑ i ∈ S, (c i : ℝ) := by
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _
    calc ∑ a ∈ insert none (S.image (ancF S c P0)), Xf a
        ≤ ∑ a ∈ insert none G, Xf a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit fun a _ _ => hXf0 a
      _ = X0 + ∑ a ∈ G, Xf a := by rw [Finset.sum_insert hnG]
      _ ≤ X0 + 2 / P0 * ∑ i ∈ S, (c i : ℝ) := by
          refine add_le_add le_rfl (hsumG.trans ?_)
          rw [← hfib, Finset.mul_sum]
          exact Finset.sum_le_sum fun b _ => hbin b
      _ ≤ B * n := hB

end Free

/-! ### A ply clause from a total-grade bound -/

section SumF
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts}

/-- **Any ply clause from a total-grade bound** (any classification, any class `d`, any budget `B` in
place of `Guard`'s): at every surviving term of every capped shell, if the copies of class `d` have grade
`≤ n` and total grade `≤ (B − 1) P₀ n / 2`, they carry a `PlyCert` with budget `B`. Consumers: `preb`
(`B = 2C_AC_G`, threshold `≈ 484 n` at `kT`), `thin` (`B = 24`, `≈ 3105 n`). -/
theorem ply_of_sum {cls : YClassR F γ} (d : Del) (B : ℝ) (hP : 1 ≤ k.P0) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (τ : CLEx L)
    (hle : ∀ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d,
      (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ grade F γ ω L j i)
    (hsum : (grade F γ ω L j i : ℝ) + 2 / k.P0 *
        ∑ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d,
          (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ B * grade F γ ω L j i) :
    Nonempty (PlyCert (clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d)
      (gr (tagF (F := F) (γ := γ) ω τ)) k.P0 B (grade F γ ω L j i)) :=
  ⟨plyFree k.P0 hP _ B _ (Nat.cast_nonneg _)
    (fun _ hx => effC_pos k _ _ _ (Finset.mem_filter.mp hx).2) hle hsum⟩

variable (F γ cut k)

/-- **A total-grade clause** for class `d` (the sum form, like `BudShortR`): at every surviving term of
every capped shell, the copies of class `d` have grade `≤ n` and total grade `≤ T n`. -/
def SumBoundR (cls : YClassR F γ) (d : Del) (T : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        (∀ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d,
          (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ grade F γ ω L j i) ∧
        ∑ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d,
          (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ T * grade F γ ω L j i

variable {F γ cut k}

/-- **The prebirth clause from a total-grade bound** `T` with `1 + 2T/P₀ ≤ 2C_AC_G`. -/
theorem budPrebR_of_sum {cls : YClassR F γ} {T : ℝ} (hP : 1 ≤ k.P0) (hT : 1 + 2 / k.P0 * T ≤ 2 * k.CA * k.CG)
    (h : SumBoundR F γ cut k cls .preb T) : BudPrebR F γ cut k cls := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨hle, hs⟩ := h L ω j i t hf τ hτ hne
  refine ply_of_sum .preb _ hP τ hle ?_
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have hP' : (0 : ℝ) ≤ 2 / k.P0 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hP', mul_le_mul_of_nonneg_right hT hn]

/-- **The thin clause from a total-grade bound** `T` with `1 + 2T/P₀ ≤ 8C_θ`. -/
theorem budThinR_of_sum {cls : YClassR F γ} {T : ℝ} (hP : 1 ≤ k.P0) (hT : 1 + 2 / k.P0 * T ≤ 8 * k.Cθ)
    (h : SumBoundR F γ cut k cls .thin T) : BudThinR F γ cut k cls := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨hle, hs⟩ := h L ω j i t hf τ hτ hne
  refine ply_of_sum .thin _ hP τ hle ?_
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have hP' : (0 : ℝ) ≤ 2 / k.P0 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hP', mul_le_mul_of_nonneg_right hT hn]

end SumF

/-! ### The thresholds at `kTg` -/

/-- At `kTg`: prebirth from total grade `≤ 484 n` (`1 + 2·484/270 = 4.5852 ≤ 2C_AC_G = 4.5882`), thin from
total grade `≤ 3105 n` (`1 + 2·3105/270 = 24 ≤ 8C_θ = 24`). -/
theorem kTg_rows (Crec : QRPC.ConstRec) :
    1 ≤ (QPBXY.kTg Crec).P0 ∧
    1 + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * 484 ≤ 2 * (QPBXY.kTg Crec).CA * (QPBXY.kTg Crec).CG ∧
    1 + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * 3105 ≤ 8 * (QPBXY.kTg Crec).Cθ := by
  refine ⟨by simp [QPBXY.kTg, QPBXY.kT], ?_, ?_⟩ <;> norm_num [QPBXY.kTg, QPBXY.kT]

end QRM7
