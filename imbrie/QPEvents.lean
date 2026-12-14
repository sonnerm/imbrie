import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPMembers

/-! # QPEvents · the event family `Ev L e` of the run

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §2.3; decision D3 of `QP_DP_log.md`.

`Ev F γ L e` is the union of four members (MR §3, RS 2.4 row `Ev`, CP2 assembly §2):

* **null** `𝓝_{box e}` (MR §3 (N), Lemma M2): for every key;
* **mask** `𝓜_J`, `J = box e ⊂ Λ`, only at a regular scale `a` with `a ≤ a_0|J|` (RS 3.c.1);
* **original-box gap** `𝓛_{a,J}` on the canonical key `(a, Ĵ)`, `Ĵ = [min J − 1, max J] = box e`,
  `J ⊂ Λ`, `|J| ≤ C_cmp a`, threshold `δ_a = (√(C_dim a) + 1) ε^{κ_B a}`, read with the run's coupling
  `(P γ).γ = ε^B` (MR §3 (L), CP2 Comparison (23));
* **the seed hull** `cyl_{box e}(seedObs e)`: the cylinder hull over the key's box of the set of unit
  samples with a hard site on which the canonical run creates a nonzero seed whose **canonical key**
  is `e` (prefix seeds: `preKey`, the clipped prefix box `Q_x^pre` of RS 1.3 / CC D8; regular seeds:
  `regKey`, the canonical box `Q̂_g = [min Q_g − 1, max Q_g]` of the residual box `Q_g = RP.boxG`).

**Departure from CP2 (decision D3).** CP2 puts into `Ev` its explicit Type I event (prices (2.3)),
its canonical Type II event (prices (6.9)) and the prefix events of CC D8, and proves separately that
every actual seed lies in them (the cover). Here the member is the hull of the actual seeds itself.
Then the cover is true by definition (`subset_cylHull`) and `indep` needs nothing, while the price of
the hull is reduced, by `QPCyl.cylHull_subset`, to *exactly* CP2's two statements for its explicit
events: they are `box e`-local and contain the actual seeds, and they have the price. So the
mathematical content is unchanged (CC 7.3: the price is proved for the same sets that cover), and the
event family is a Lean definition now, before the Type I and Type II catalogues exist in Lean.

Proved here: every member, hence `Ev`, depends only on the blocks of `box e` (`Ev_depOn`).
Instances: `mem_Ev_null` (any non-unit block), `mem_Ev_mask` (an all-soft interval at an admissible
scale), `seedObs_subset_Ev`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPCyl QPMembers QPRun

namespace QPEvents

/-! ## Canonical keys of the seeds -/

/-- The prefix key of a seed interval `I` (RS 1.3, CC D8): scale `a_pre = a 0`, box
`Q_x^pre = [x − a_0 − 2, x + a_0 + 2] ∩ Λ̂`, `Λ̂ = [−1, L−1]`, at the point `x = max(min I, 0)` of
`I` (a seed interval meets `Λ`). -/
def preKey (P : PX.Params) (L : ℕ) (I : PP.Iv) : CD.Key :=
  (P.a 0, max (max I.lo 0 - (P.a 1 : ℤ) - 2) (-1), min (max I.lo 0 + (P.a 1 : ℤ) + 2) ((L : ℤ) - 1))

/-- The regular key of a selected record `i` at step `j` (machine stage `j + 1`): scale
`a (j+1)`, box `Q̂_g = [min Q_g − 1, max Q_g]` with `Q_g = RP.boxG` (RS (X8), D7.8). -/
def regKey (bp : BoxPar) (P : PX.Params) (j : ℕ) (R : PP.Reg) {L : ℕ} (X : PX.State L)
    (i : X.ord.idx) : CD.Key :=
  (P.a (j + 1), (boxG bp P 0 R X i).lo - 1, (boxG bp P 0 R X i).hi)

variable (F : RuleFam)

/-- The canonical keys of the nonzero seeds of machine stage `j`. -/
def seedKeysAt (γ : ℝ) (ω : Disorder) (L : ℕ) : ℕ → Set CD.Key
  | 0 => {e | ∃ s ∈ F.seedsAt γ ω L 0, s.nz = true ∧ preKey (F.P γ) L s.iv = e}
  | j + 1 => {e | ∃ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
      Weak.R (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0 ∧
      regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i = e}

/-- **The actual obstructions of the key `e`**: unit samples with a hard site in `Λ` on which the
canonical run creates a nonzero seed whose canonical key is `e`. -/
def seedObs (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ F.HardIn L ω ∧ ∃ j, e ∈ seedKeysAt F γ ω L j}

/-- `e`'s scale is a regular scale `a (k+1)` of the rule (machine stage `k + 1`). -/
def RegScale (γ : ℝ) (e : CD.Key) : Prop := ∃ k, CD.scale e = (F.P γ).a (k + 1)

/-- The admissibility of a mask key `(a, J)`: regular scale, `J ⊂ Λ` nonempty, `a ≤ a_0|J|`. -/
def MaskKey (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  RegScale F γ e ∧ 0 ≤ CD.lo e ∧ CD.hi e < L ∧ CD.lo e ≤ CD.hi e ∧
    (CD.scale e : ℤ) ≤ ((F.P γ).a 1 : ℤ) * (CD.hi e - CD.lo e + 1)

/-- The admissibility of a gap key `(a, Ĵ)`, `J = [lo + 1, hi]`: regular scale, `J ⊂ Λ` nonempty,
`|J| ≤ C_cmp a`. -/
def GapKey (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  RegScale F γ e ∧ -1 ≤ CD.lo e ∧ CD.lo e < CD.hi e ∧ CD.hi e < L ∧
    CD.hi e - CD.lo e ≤ (F.Ccmp : ℤ) * CD.scale e

/-- The mask member. -/
def maskMem (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  if MaskKey F γ L e then maskSet F.bp.τ0 (CD.box e) else ∅

/-- The original-box gap member, with the run's coupling `(P γ).γ = ε^B`. -/
def gapMem (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  if GapKey F γ L e then
    gapSet (F.P γ).γ (gapThr F.Cdim (F.P γ).ε F.bp.κB (CD.scale e)) (CD.lo e) (CD.hi e)
  else ∅

/-- **The event family** `Ev F γ L e`. -/
def Ev (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  nullEv (CD.box e) ∪ maskMem F γ L e ∪ gapMem F γ L e ∪ cylHull (CD.box e) (seedObs F γ L e)

/-! ## Locality: every member depends only on the blocks of the key's box -/

theorem maskMem_depOn (γ : ℝ) (L : ℕ) (e : CD.Key) : DepOn (maskMem F γ L e) (CD.box e) := by
  unfold maskMem
  split_ifs
  · exact maskSet_depOn _ _
  · exact DepOn.empty _

theorem gapMem_depOn (γ : ℝ) (L : ℕ) (e : CD.Key) : DepOn (gapMem F γ L e) (CD.box e) := by
  unfold gapMem
  split_ifs with h
  · exact gapSet_depOn _ _ h.2.2.1.le
  · exact DepOn.empty _

/-- **Every `Ev L e` is a cylinder over the blocks of `box e`** (MR §3 Remark 1; CP2 §3: "events are
cylinders over their keys' boxes"). This is the locality hypothesis of M1's product bound. -/
theorem Ev_depOn (γ : ℝ) (L : ℕ) (e : CD.Key) : DepOn (Ev F γ L e) (CD.box e) :=
  (((nullEv_depOn _).union (maskMem_depOn F γ L e)).union (gapMem_depOn F γ L e)).union
    (cylHull_depOn _ _)

/-! ## Membership -/

theorem mem_Ev_null {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder} (h : ω ∈ nullEv (CD.box e)) :
    ω ∈ Ev F γ L e :=
  Or.inl (Or.inl (Or.inl h))

theorem mem_Ev_mask {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder} (hk : MaskKey F γ L e)
    (h : ω ∈ maskSet F.bp.τ0 (CD.box e)) : ω ∈ Ev F γ L e := by
  refine Or.inl (Or.inl (Or.inr ?_))
  simp only [maskMem, hk, ↓reduceIte]
  exact h

theorem mem_Ev_of_mask {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder} (h : ω ∈ maskMem F γ L e) :
    ω ∈ Ev F γ L e :=
  Or.inl (Or.inl (Or.inr h))

theorem mem_Ev_of_gap {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder} (h : ω ∈ gapMem F γ L e) :
    ω ∈ Ev F γ L e :=
  Or.inl (Or.inr h)

theorem seedObs_subset_Ev (γ : ℝ) (L : ℕ) (e : CD.Key) : seedObs F γ L e ⊆ Ev F γ L e :=
  fun _ h => Or.inr (subset_cylHull _ _ h)

/-- **The seed cover is free**: on the hard unit sector a nonzero seed's canonical key occurs. -/
theorem mem_Ev_seedKey {γ : ℝ} {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω)
    {j : ℕ} {e : CD.Key} (he : e ∈ seedKeysAt F γ ω L j) : ω ∈ Ev F γ L e :=
  seedObs_subset_Ev F γ L e ⟨hu, hh, j, he⟩

end QPEvents
