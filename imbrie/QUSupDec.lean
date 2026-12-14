import imbrie.QUGCdCollar
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YSkel
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSupDec · the start of the local run acts only where the local sample couples (worker QUSup)

Round of 2026-12-07 21:00 (extra worker `QUSup`). Log: `imbrie/QU_SUP_log.md` §2.

A site `z` is **decoupled** in a sample (`Dec ω o z`) if its field and both of its bonds are zero. Then the
bare energy does not see `z` (`bareEnergy_add_dec`): the gap of a letter at `z` vanishes, so its
generator is `0` (`f_δ(0) = 0`), and a bracket with that letter vanishes, since nothing else reads `z`.

**The decoupling predicate** `Qd` on a prefix sector: its row is `0`, or it is a single letter at a
decoupled site (`DLeaf`), or it does not flip and does not read the decoupled sites and its visit misses
them (`Off`, `VisOff`). It is closed under the prefix's constructors (`runClosed_dec`, `pendClosed_dec`),
at EVERY mask, so every sector of `Prefix.run` and of the pending families satisfies it
(`I1YSkel.run_Q`, `prun_Q`). Hence, at the canonical start at any mask (`FC.startStYm`):

* **`pos_dec`**: every positive atom is `0`, or its visit misses the decoupled sites and it acts on the
  buffer of its visit minus the decoupled sites; **`ord_dec`** the same for the ordinary records;
  **`pend_dec`** the same for the pending records, or a single transverse letter at a decoupled site.

The local sample `ofBox e x` is `(0, 1, 0)` off `box e`, so every site `z` with `z ∉ box e` and
`z − 1 ∉ box e` (the sites `≤ lo e − 1` and `≥ hi e + 2`) is decoupled (`dec_ofBox`), and the coupled
region is `[lo e, hi e + 1]` (`coupled_of_not_dec`). **`localPos_dec`**, **`localOrd_dec`**: at every
input `x`, at the local mask `maskL e r` (or any other), every positive atom and every ordinary record of
the local start whose visit meets a decoupled site is `0`; every other one acts on the buffer of its
visit inside `[lo e, hi e + 1]`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSup

open MBL ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YSkel PX.FC
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Decoupled sites and the bare energy -/

section Energy
variable (ω : Disorder) (o : ℤ)

/-- **A decoupled site** of the sample: no field, and both bonds at the site are zero. -/
def Dec (z : Fin L) : Prop :=
  field ω (o + (z.val : ℤ)) = 0 ∧ bond ω (o + (z.val : ℤ) - 1) = 0 ∧ bond ω (o + (z.val : ℤ)) = 0

theorem leftSpin_add (s d : Config L) (k : Fin (L + 1))
    (h : ∀ i : Fin L, i.val + 1 = k.val → d i = 0) : leftSpin (s + d) k = leftSpin s k := by
  induction k using Fin.cases with
  | zero => rfl
  | succ i =>
    have hi : d i = 0 := h i (by simp)
    simp only [leftSpin, Fin.cases_succ, Pi.add_apply, hi, add_zero]

theorem rightSpin_add (s d : Config L) (k : Fin (L + 1))
    (h : ∀ i : Fin L, i.val = k.val → d i = 0) : rightSpin (s + d) k = rightSpin s k := by
  induction k using Fin.lastCases with
  | last => simp [rightSpin]
  | cast i =>
    have hi : d i = 0 := h i (by simp)
    simp only [rightSpin, Fin.lastCases_castSucc, Pi.add_apply, hi, add_zero]

/-- **The bare energy does not see the decoupled sites**: changing a configuration only at decoupled
sites does not change its bare energy. -/
theorem bareEnergy_add_dec (s d : Config L) (hd : ∀ i, d i ≠ 0 → Dec ω o i) :
    bareEnergy ω o (s + d) = bareEnergy ω o s := by
  unfold bareEnergy
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : d i = 0
    · simp [h]
    · simp [(hd i h).1]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hb : bond ω (o + (k.val : ℤ) - 1) = 0
    · simp [hb]
    · have hl : leftSpin (s + d) k = leftSpin s k := by
        refine leftSpin_add s d k fun i hi => ?_
        by_contra h
        apply hb
        have e : o + (k.val : ℤ) - 1 = o + (i.val : ℤ) := by omega
        rw [e]
        exact (hd i h).2.2
      have hr : rightSpin (s + d) k = rightSpin s k := by
        refine rightSpin_add s d k fun i hi => ?_
        by_contra h
        apply hb
        have e : o + (k.val : ℤ) - 1 = o + (i.val : ℤ) - 1 := by omega
        rw [e]
        exact (hd i h).2.1
      rw [hl, hr]

/-- The gap of a sector whose flip sits on decoupled sites vanishes. -/
theorem gap_zero_of_dec (x : Prefix.Regular L) (hf : ∀ i, x.flip i ≠ 0 → Dec ω o i)
    (s : Config L) : Prefix.gap ω o x s = 0 := by
  unfold Prefix.gap
  rw [bareEnergy_add_dec ω o s x.flip hf]
  ring

/-- The gap of a sector that does not flip a decoupled site does not read the decoupled sites. -/
theorem gap_off (x : Prefix.Regular L) (s t : Config L) (hst : ∀ i, ¬ Dec ω o i → s i = t i) :
    Prefix.gap ω o x s = Prefix.gap ω o x t := by
  have hd : ∀ i, (t - s) i ≠ 0 → Dec ω o i := by
    intro i hi
    by_contra hn
    exact hi (by rw [Pi.sub_apply, hst i hn, sub_self])
  have h1 : bareEnergy ω o t = bareEnergy ω o s := by
    have e : s + (t - s) = t := by abel
    calc bareEnergy ω o t = bareEnergy ω o (s + (t - s)) := by rw [e]
      _ = bareEnergy ω o s := bareEnergy_add_dec ω o s (t - s) hd
  have h2 : bareEnergy ω o (t + x.flip) = bareEnergy ω o (s + x.flip) := by
    have e : t + x.flip = (s + x.flip) + (t - s) := by abel
    rw [e, bareEnergy_add_dec ω o (s + x.flip) (t - s) hd]
  unfold Prefix.gap
  rw [h1, h2]

end Energy

/-! ## 2. The decoupling predicate and its closure -/

section Pred
variable (ω : Disorder) (o : ℤ)

/-- The sector neither flips nor reads a decoupled site. -/
def Off {b : Bool} (x : Prefix.Term L b) : Prop :=
  (∀ i, Dec ω o i → x.flip i = 0) ∧
    ∀ s t : Config L, (∀ i, ¬ Dec ω o i → s i = t i) → x.row s = x.row t

/-- The visit misses the decoupled sites. -/
def VisOff (I : Ival) : Prop := ∀ i : Fin L, I.Mem (i.val : ℤ) → ¬ Dec ω o i

/-- The sector is one letter at a decoupled site: visit `{z}`, flip `X_z`, constant row. -/
def DLeaf {b : Bool} (x : Prefix.Term L b) : Prop :=
  ∃ z : Fin L, Dec ω o z ∧ x.visit = Ival.point (z.val : ℤ) ∧ x.flip = Pi.single z 1 ∧
    ∀ s t, x.row s = x.row t

/-- **The decoupling predicate** (a pair predicate for `I1YSkel.run_Q`; the roster term is not read). -/
def Qd {b : Bool} (x : Prefix.Term L b) (_y : RT L) : Prop :=
  x.row = 0 ∨ DLeaf ω o x ∨ (Off ω o x ∧ VisOff (L := L) ω o x.visit)

theorem single_ne_zero (z : Fin L) : (Pi.single z (1 : Fin 2) : Config L) ≠ 0 := by
  intro h
  have := congrFun h z
  simp at this

theorem add_single_off (s : Config L) {z : Fin L} (hz : Dec ω o z) :
    ∀ i, ¬ Dec ω o i → (s + (Pi.single z 1 : Config L)) i = s i := by
  intro i hi
  have hne : i ≠ z := fun e => hi (e ▸ hz)
  simp [Pi.single_eq_of_ne hne]

theorem hull_mem {I J : Ival} (hJ : Prefix.Joins I J) {x : ℤ} (hx : (I.hull J).Mem x) :
    I.Mem x ∨ J.Mem x := by
  obtain ⟨h1, h2⟩ := hJ
  obtain ⟨hx1, hx2⟩ := hx
  rw [QULa.hull_lo] at hx1
  rw [QULa.hull_hi] at hx2
  have := QULa.ival_hi_ge I
  have := QULa.ival_hi_ge J
  unfold Ival.Mem
  omega

/-- A bracket of two sectors whose visits do not join has row `0`. -/
theorem bracket_row_sep (g : Prefix.Generator L) (x : Prefix.Regular L)
    (h : ¬ Prefix.Joins g.visit x.visit) : (Prefix.bracket g x).row = 0 := by
  have disj : ∀ {I J : Ival}, ¬ Prefix.Joins I J → ∀ i : Fin L, Prefix.InBuffer I i →
      ¬ J.Mem i.val := by
    intro I J hh i hi
    unfold Prefix.InBuffer at hi
    unfold Prefix.Joins at hh
    unfold Ival.Mem
    omega
  have h' : ¬ Prefix.Joins x.visit g.visit := fun hh => h ⟨hh.2, hh.1⟩
  funext s
  have ex : x.row (s + g.flip) = x.row s := x.reads _ _ fun i hi => by
    simp [g.inside i (disj h' i hi)]
  have eg : g.row (s + x.flip) = g.row s := g.reads _ _ fun i hi => by
    simp [x.inside i (disj h i hi)]
  show g.row s * x.row (s + g.flip) - x.row s * g.row (s + x.flip) = 0
  rw [ex, eg]
  ring

theorem qd_leaf (γ : ℝ) (i : Fin L) (y : RT L) : Qd ω o (Prefix.leaf γ ω o i) y := by
  by_cases hz : Dec ω o i
  · exact Or.inr (Or.inl ⟨i, hz, rfl, rfl, fun _ _ => rfl⟩)
  · refine Or.inr (Or.inr ⟨⟨fun j hj => ?_, fun _ _ _ => rfl⟩, fun j hj => ?_⟩)
    · have hne : j ≠ i := fun e => hz (e ▸ hj)
      show (Pi.single i 1 : Config L) j = 0
      simp [Pi.single_eq_of_ne hne]
    · have hji : j = i := by
        obtain ⟨a, b⟩ := hj
        simp only [Prefix.leaf, Ival.point, Ival.hi] at a b
        exact Fin.ext (by omega)
      exact hji ▸ hz

theorem qd_scale (c : ℝ) (x : Prefix.Regular L) (y y' : RT L) (h : Qd ω o x y) :
    Qd ω o (Prefix.scale c x) y' := by
  rcases h with h0 | ⟨z, hz, hv, hf, hr⟩ | ⟨⟨hf, hr⟩, hv⟩
  · exact Or.inl (I1YSkel.scale_row_zero c h0)
  · exact Or.inr (Or.inl ⟨z, hz, hv, hf, fun s t => by simp [Prefix.scale, hr s t]⟩)
  · exact Or.inr (Or.inr ⟨⟨hf, fun s t hst => by simp [Prefix.scale, hr s t hst]⟩, hv⟩)

theorem qd_diag (x : Prefix.Regular L) (y y' : RT L) (h : Qd ω o x y) :
    Qd ω o (Prefix.diagonalPart x) y' := by
  rcases h with h0 | ⟨z, hz, hv, hf, hr⟩ | hoff
  · exact qd_scale ω o _ x y y' (Or.inl h0)
  · left
    funext s
    simp [Prefix.diagonalPart, Prefix.scale, hf]
  · exact qd_scale ω o _ x y y' (Or.inr (Or.inr hoff))

theorem qd_off (x : Prefix.Regular L) (y y' : RT L) (h : Qd ω o x y) :
    Qd ω o (Prefix.offPart x) y' :=
  qd_scale ω o _ x y y' h

theorem qd_invert (χ : Cutoff) (n : Numerics) (x : Prefix.Regular L) (y y' : RT L)
    (h : Qd ω o x y) : Qd ω o (Prefix.invert χ n ω o x) y' := by
  rcases h with h0 | ⟨z, hz, hv, hf, hr⟩ | ⟨⟨hf, hr⟩, hv⟩
  · left
    funext s
    show χ.fδ _ _ * x.row s = 0
    simp [h0]
  · left
    funext s
    have hg : Prefix.gap ω o x s = 0 := gap_zero_of_dec ω o x (fun i hi => by
      rw [hf] at hi
      by_cases e : i = z
      · exact e ▸ hz
      · exact absurd (by simp [Pi.single_eq_of_ne e]) hi) s
    show χ.fδ _ (Prefix.gap ω o x s) * x.row s = 0
    rw [hg]
    simp [Cutoff.fδ]
  · refine Or.inr (Or.inr ⟨⟨hf, fun s t hst => ?_⟩, hv⟩)
    show χ.fδ _ (Prefix.gap ω o x s) * x.row s = χ.fδ _ (Prefix.gap ω o x t) * x.row t
    rw [gap_off ω o x s t hst, hr s t hst]

theorem qd_bracket (g : Prefix.Generator L) (x : Prefix.Regular L) (y y' y'' : RT L)
    (hg : Qd ω o g y) (hx : Qd ω o x y') : Qd ω o (Prefix.bracket g x) y'' := by
  have hrow : ∀ s, (Prefix.bracket g x).row s =
      g.row s * x.row (s + g.flip) - x.row s * g.row (s + x.flip) := fun _ => rfl
  rcases hg with g0 | ⟨z, hz, hgv, hgf, hgr⟩ | ⟨⟨hgf, hgr⟩, hgv⟩
  · left; funext s; rw [hrow]; simp [g0]
  · rcases hx with x0 | ⟨z', hz', hxv, hxf, hxr⟩ | ⟨⟨hxf, hxr⟩, hxv⟩
    · left; funext s; rw [hrow]; simp [x0]
    · left; funext s; rw [Pi.zero_apply, hrow, hxr (s + g.flip) s, hgr (s + x.flip) s]; ring
    · left; funext s; rw [Pi.zero_apply, hrow, hgf, hxr (s + Pi.single z 1) s (add_single_off ω o s hz),
        hgr (s + x.flip) s]
      ring
  · rcases hx with x0 | ⟨z', hz', hxv, hxf, hxr⟩ | ⟨⟨hxf, hxr⟩, hxv⟩
    · left; funext s; rw [hrow]; simp [x0]
    · left; funext s; rw [Pi.zero_apply, hrow, hxf, hgr (s + Pi.single z' 1) s (add_single_off ω o s hz'),
        hxr (s + g.flip) s]
      ring
    · by_cases hJ : Prefix.Joins g.visit x.visit
      · refine Or.inr (Or.inr ⟨⟨fun i hi => ?_, fun s t hst => ?_⟩, fun i hi => ?_⟩)
        · show (g.flip + x.flip) i = 0
          rw [Pi.add_apply, hgf i hi, hxf i hi, add_zero]
        · have h1 : ∀ i, ¬ Dec ω o i → (s + g.flip) i = (t + g.flip) i := fun i hi => by
            simp [hst i hi]
          have h2 : ∀ i, ¬ Dec ω o i → (s + x.flip) i = (t + x.flip) i := fun i hi => by
            simp [hst i hi]
          rw [hrow, hrow, hgr s t hst, hxr _ _ h1, hxr s t hst, hgr _ _ h2]
        · rcases hull_mem hJ hi with h | h
          · exact hgv i h
          · exact hxv i h
      · exact Or.inl (bracket_row_sep g x hJ)

theorem qd_residual (χ : Cutoff) (n : Numerics) (x : Prefix.Regular L) (y y' : RT L)
    (h : Qd ω o x y) : Qd ω o (Prefix.residual χ n ω o x) y' := by
  have hrow : ∀ s, (Prefix.residual χ n ω o x).row s =
      x.row s - Prefix.gap ω o x s * (χ.fδ (Prefix.cutoff n ω o x.visit) (Prefix.gap ω o x s) *
        x.row s) := fun _ => rfl
  rcases h with h0 | ⟨z, hz, hv, hf, hr⟩ | ⟨⟨hf, hr⟩, hv⟩
  · left; funext s; rw [hrow]; simp [h0]
  · have hg : ∀ s, Prefix.gap ω o x s = 0 := gap_zero_of_dec ω o x (fun i hi => by
      rw [hf] at hi
      by_cases e : i = z
      · exact e ▸ hz
      · exact absurd (by simp [Pi.single_eq_of_ne e]) hi)
    refine Or.inr (Or.inl ⟨z, hz, hv, hf, fun s t => ?_⟩)
    rw [hrow, hrow, hg s, hg t]
    simp [hr s t]
  · refine Or.inr (Or.inr ⟨⟨hf, fun s t hst => ?_⟩, hv⟩)
    rw [hrow, hrow, gap_off ω o x s t hst, hr s t hst]

/-- **The decoupling predicate is closed under the prefix's constructors**, at every mask. -/
theorem runClosed_dec (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) :
    RunClosed (L := L) χ n mask γ ω o (Qd ω o) (Qd ω o) where
  leaf := fun i _ => qd_leaf ω o γ i _
  diag := fun x y _ h => qd_diag ω o x y _ h
  off := fun x y _ h => qd_off ω o x y _ h
  gen := fun x y _ h => qd_invert ω o χ n _ _ _ (qd_off ω o x y y h)
  br := fun g g' x y _ hg _ hx => qd_bracket ω o g x g' y _ hg hx
  sc := fun c x y _ h => qd_scale ω o (c : ℝ) x y _ h

theorem pendClosed_dec (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) :
    PendClosed (L := L) χ n mask γ ω o (Qd ω o) (Qd ω o) (Qd ω o) where
  soft := fun i _ => qd_leaf ω o γ i _
  res := fun x y _ h => qd_residual ω o χ n _ _ _ (qd_off ω o x y y h)
  br := fun g g' x y _ hg _ hx => qd_bracket ω o g x g' y _ hg hx
  sc := fun c x y _ h => qd_scale ω o (c : ℝ) x y _ h

end Pred

/-! ## 3. Supports -/

section Supp
variable (ω : Disorder) (o : ℤ)

/-- The sites of the buffer of `I` that are not decoupled. -/
def offBuf (I : Ival) : Finset (Fin L) :=
  Finset.univ.filter fun i => Prefix.InBuffer I i ∧ ¬ Dec ω o i

/-- A sector that neither flips nor reads a decoupled site acts on its buffer minus the decoupled sites. -/
theorem supp_of_off {b : Bool} (x : Prefix.Term L b) (h : Off ω o x) :
    MFI.SupportedOn (offBuf ω o x.visit) x.value := by
  set S := offBuf ω o x.visit with hS
  have hmem : ∀ i, i ∈ S ↔ Prefix.InBuffer x.visit i ∧ ¬ Dec ω o i := fun i => by
    simp [hS, offBuf]
  have out : ∀ i, i ∉ S → x.flip i = 0 := by
    intro i hi
    rw [hmem] at hi
    by_cases hd : Dec ω o i
    · exact h.1 i hd
    · apply x.inside
      intro hm
      apply hi
      refine ⟨?_, hd⟩
      obtain ⟨a, b⟩ := hm
      unfold Prefix.InBuffer
      constructor <;> omega
  have rd : ∀ s t : Config L, (∀ i ∈ S, s i = t i) → x.row s = x.row t := by
    intro s t hst
    let u : Config L := fun i => if Prefix.InBuffer x.visit i then s i else t i
    have h1 : x.row s = x.row u := x.reads s u fun i hi => by simp [u, hi]
    have h2 : x.row u = x.row t := h.2 u t fun i hi => by
      by_cases hb : Prefix.InBuffer x.visit i
      · simp only [u, hb, ↓reduceIte]
        exact hst i ((hmem i).2 ⟨hb, hi⟩)
      · simp [u, hb]
    exact h1.trans h2
  apply CrowdedRun.Entries.support
  constructor
  · intro s t fail
    have ne : t ≠ s + x.flip := by
      rintro rfl
      apply fail
      intro i hi
      simp [out i hi]
    simp [Prefix.Term.value, GraphRotation.op, ne]
  · intro s t same w
    have eq : splice S t w = splice S s w + x.flip ↔ t = s + x.flip := by
      constructor
      · intro e
        funext i
        by_cases hi : i ∈ S
        · simpa [splice, hi] using congrFun e i
        · simp [out i hi, same i hi]
      · rintro rfl
        funext i
        by_cases hi : i ∈ S
        · simp [splice, hi]
        · simp [splice, hi, out i hi]
    have rr := rd (splice S s w) s (fun i hi => by simp [splice, hi])
    simp [Prefix.Term.value, GraphRotation.op, eq, rr]

/-- **What the predicate gives**: value `0`, or one letter at a decoupled site, or the visit misses
the decoupled sites and the sector acts on its buffer minus them. -/
theorem value_of_qd {b : Bool} (x : Prefix.Term L b) (y : RT L) (h : Qd ω o x y) :
    x.value = 0 ∨ DLeaf ω o x ∨
      (VisOff (L := L) ω o x.visit ∧ MFI.SupportedOn (offBuf ω o x.visit) x.value) := by
  rcases h with h0 | hl | ⟨ho, hv⟩
  · exact Or.inl (I1YSkel.value_of_row_zero h0)
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr ⟨hv, supp_of_off ω o x ho⟩)

/-- A diagonal sector that is one letter has value `0`. -/
theorem value_zero_of_dleaf_diag {b : Bool} (x : Prefix.Term L b) (h : DLeaf ω o x)
    (hd : x.value.IsDiag) : x.value = 0 := by
  obtain ⟨z, -, -, hf, -⟩ := h
  ext s t
  by_cases e : s = t
  · subst e
    have hne : s ≠ s + x.flip := by
      intro h'
      have := congrFun h' z
      rw [hf] at this
      simp at this
    simp [Prefix.Term.value, GraphRotation.op, hne]
  · exact hd e

end Supp

/-! ## 4. The canonical start at any mask -/

section Start
variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)

theorem runQ_dec : RunQ (Qd ω o) (Qd ω o) (outYm P n μ ω o L) (sOutYm P μ o L) :=
  run_Q (runClosed_dec ω o P.χ n μ P.γ) (K P) (K P)

theorem pos_qd (i : PosIdxR (sOutYm P μ o L)) :
    Qd ω o (posTermYm P n μ ω o L i) (posRT _ i) :=
  (lq_get (runQ_dec P n μ ω o L).diag (Fin.cast (outRelYm P n μ ω o L).diag.length.symm i.1)).2

theorem ordIso_dec : HoldsF (Qd ω o) (ordIsoYm P n μ ω o L) :=
  holds_add (holds_ofList (runQ_dec P n μ ω o L).reg)
    (tailIso_holds (runClosed_dec ω o P.χ n μ P.γ).br (runClosed_dec ω o P.χ n μ P.γ).sc _ _
      (runQ_dec P n μ ω o L).tail)

theorem ord_qd (i : OrdIdxR (sOutYm P μ o L)) :
    Qd ω o (ordTermYm P n μ ω o L i) (ordRT _ i) :=
  (ordIso_dec P n μ ω o L).symm i.1

theorem pend_qd (q : PendIdxR (sOrigsYm P μ o L)) :
    Qd ω o (pendTermYm P n μ ω o L q) (pendRT _ q) :=
  (((prun_Q (runClosed_dec ω o P.χ n μ P.γ) (pendClosed_dec ω o P.χ n μ P.γ) (K P) (K P)).get _
    (origIdxYm P n μ ω o L q.1)).2).symm q.2.1

/-- **Positive atoms of the canonical start, at any mask**: `0`, or the visit misses the decoupled
sites and the atom acts on the buffer of its visit minus them. -/
theorem pos_dec (i : PosIdxR (sOutYm P μ o L)) :
    (posTermYm P n μ ω o L i).value = 0 ∨
      (VisOff (L := L) ω o (posTermYm P n μ ω o L i).visit ∧
        MFI.SupportedOn (offBuf ω o (posTermYm P n μ ω o L i).visit)
          (posTermYm P n μ ω o L i).value) := by
  have hd : (posTermYm P n μ ω o L i).value.IsDiag :=
    (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)).1
  rcases value_of_qd ω o _ _ (pos_qd P n μ ω o L i) with h0 | hl | h
  · exact Or.inl h0
  · exact Or.inl (value_zero_of_dleaf_diag ω o _ hl hd)
  · exact Or.inr h

/-- **Ordinary records of the canonical start, at any mask**: `0`, one letter at a decoupled site, or
the visit misses the decoupled sites and the record acts on its buffer minus them. -/
theorem ord_dec (i : OrdIdxR (sOutYm P μ o L)) :
    (ordTermYm P n μ ω o L i).value = 0 ∨ DLeaf ω o (ordTermYm P n μ ω o L i) ∨
      (VisOff (L := L) ω o (ordTermYm P n μ ω o L i).visit ∧
        MFI.SupportedOn (offBuf ω o (ordTermYm P n μ ω o L i).visit)
          (ordTermYm P n μ ω o L i).value) :=
  value_of_qd ω o _ _ (ord_qd P n μ ω o L i)

/-- **Pending records of the canonical start, at any mask**: the same trichotomy. -/
theorem pend_dec (q : PendIdxR (sOrigsYm P μ o L)) :
    (pendTermYm P n μ ω o L q).value = 0 ∨ DLeaf ω o (pendTermYm P n μ ω o L q) ∨
      (VisOff (L := L) ω o (pendTermYm P n μ ω o L q).visit ∧
        MFI.SupportedOn (offBuf ω o (pendTermYm P n μ ω o L q).visit)
          (pendTermYm P n μ ω o L q).value) :=
  value_of_qd ω o _ _ (pend_qd P n μ ω o L q)

end Start

/-! ## 5. The local sample -/

section Local
open QPT1Price QPRLT1

variable {e : CD.Key}

/-- **The decoupled sites of the local sample**: every site `z` with `z ∉ box e` and `z − 1 ∉ box e`. -/
theorem dec_ofBox (x : coords e → ℝ) (z : Fin L) (h1 : (z.val : ℤ) ∉ CD.box e)
    (h2 : (z.val : ℤ) - 1 ∉ CD.box e) : Dec (ofBox e x) 0 z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zero_add]
    exact QUGCdCollar.field_out x h1
  · rw [zero_add]
    exact QUGCdCollar.bond_out x h2
  · rw [zero_add]
    exact QUGCdCollar.bond_out x h1

/-- **A coupled site of the local sample lies in `[lo e, hi e + 1]`.** -/
theorem coupled_of_not_dec (x : coords e → ℝ) {z : Fin L} (h : ¬ Dec (ofBox e x) 0 z) :
    CD.lo e ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ CD.hi e + 1 := by
  by_contra hc
  apply h
  refine dec_ofBox x z ?_ ?_ <;> simp only [CD.box, Finset.mem_Icc] <;> omega

/-- The buffer of a visit, minus the decoupled sites of the local sample, lies in `[lo e, hi e + 1]`. -/
theorem offBuf_ofBox (x : coords e → ℝ) (I : Ival) {z : Fin L}
    (hz : z ∈ offBuf (ofBox e x) 0 I) :
    Prefix.InBuffer I z ∧ CD.lo e ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ CD.hi e + 1 := by
  simp only [offBuf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact ⟨hz.1, coupled_of_not_dec x hz.2⟩

/-- **The positive atoms of the local start act only where the local sample couples**: at every input
`x` and every mask `μ` (in particular `maskL e r`), a positive atom whose visit meets a decoupled site
(a site `≤ lo e − 1` or `≥ hi e + 2`) is `0`; every other one acts on the buffer of its visit inside
`[lo e, hi e + 1]`. -/
theorem localPos_dec (P : Params) (n : Numerics) (μ : ℤ → Bool) (x : coords e → ℝ)
    (i : PosIdxR (sOutYm P μ 0 L)) :
    (posTermYm P n μ (ofBox e x) 0 L i).value = 0 ∨
      ((∀ z : Fin L, (posTermYm P n μ (ofBox e x) 0 L i).visit.Mem (z.val : ℤ) →
          ¬ Dec (ofBox e x) 0 z) ∧
        MFI.SupportedOn (offBuf (ofBox e x) 0 (posTermYm P n μ (ofBox e x) 0 L i).visit)
          (posTermYm P n μ (ofBox e x) 0 L i).value) :=
  pos_dec P n μ (ofBox e x) 0 L i

/-- **The ordinary records of the local start act only where the local sample couples** (an
off-diagonal letter at a decoupled site is the third case). -/
theorem localOrd_dec (P : Params) (n : Numerics) (μ : ℤ → Bool) (x : coords e → ℝ)
    (i : OrdIdxR (sOutYm P μ 0 L)) :
    (ordTermYm P n μ (ofBox e x) 0 L i).value = 0 ∨ DLeaf (ofBox e x) 0 (ordTermYm P n μ (ofBox e x) 0 L i) ∨
      (VisOff (L := L) (ofBox e x) 0 (ordTermYm P n μ (ofBox e x) 0 L i).visit ∧
        MFI.SupportedOn (offBuf (ofBox e x) 0 (ordTermYm P n μ (ofBox e x) 0 L i).visit)
          (ordTermYm P n μ (ofBox e x) 0 L i).value) :=
  ord_dec P n μ (ofBox e x) 0 L i

end Local

end QUSup
