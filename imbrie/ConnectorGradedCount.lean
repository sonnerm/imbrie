import imbrie.ConnectorGradedReach
import imbrie.GraphMultisetCount

/-! # Live labels of the connector-graded run: an explicit `C^d` count

The label *type* of the connector-graded family (`ConnectorGradedRun.lean`)
cannot be counted geometrically: a shell index ranges over all sites outside
its principal and over all atoms of the box. Most of these labels have
identically zero rows. This file counts the others.

**Live labels** (`Live`, `LiveAtom`, sample independent, by recursion on the
rotation; `liveNext` is one step).
* Every bare flip is live; there is no atom at rotation `0`.
* A carried label is live if it was; an atom is live if it was a live atom or
  a live installed label.
* A shell `⟨i, σ⟩` is live (`LiveShell`) if its principal `i` is live and
  every connector of `σ` is a live atom whose declared interval contains the
  restored site and a site of the principal interval (`LiveIdx`, `Sp`). The
  bare connector `none` is never live in a shell.
* A new key is live if its seed is live, all its shells are live, and its
  declared interval has at most three sites per unit of degree.

`live_of_nonzero`, `liveAtom_of_nonzero`: for every sample, a label (atom)
whose row is nonzero at some configuration is live. `Live` is weaker than
"has a nonzero row"; the counts below are upper bounds for the labels with a
nonzero row at any sample.

**Anchor** (`anchor`, `atomAnchor`): the site of the bare seed followed along
seeds; it lies in the declared interval (`anchor_mem`, `atomAnchor_mem`).

**Counts.** `liveBase = 2·exp(35·10^14)`.
* `live_card_le`, `liveAtom_card_le`: at every rotation `k`, in every box `L`
  and for every arity cutoff `N`, at most `liveBase^d` live labels (atoms) of
  degree `d` have a given anchor.
* `live_reading_card_le`, `liveAtom_reading_card_le`: at most
  `(7·liveBase)^d` live labels (atoms) of degree `d` have a given site in
  their declared interval.
* `live_shell_card_le`: a principal has at most
  `shellPoly (m+1) · liveBase^m` live shell indices of connector degree `m`,
  independently of the principal.
* `nonzero_card_le`: the semantic form of the first count for one sample.

The constant is uniform but astronomically large: at rotation `k+1` the
shells of connector degree `m < 2·cut k` number up to
`shellPoly (2 cut k)·a^m` per principal, a polynomial of degree five in
`cut k`, and this polynomial multiplies the multiset fee
`exp(−(4/5)^k cut k)/(1 − exp(−(4/5)^k))` of `GraphMultisetCount`. The sum
over rotations converges, but the early rotations are bounded crudely.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded.Count
open GraphPhysicalClasses GraphMultisetCount
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-! ## Anchors -/

/-- The anchor of a label: the site of its bare seed, followed along seeds. -/
def anchor (L N : ℕ) : (k : ℕ) → (cfamily L N k).Label → Fin L
  | 0, i => (i : Fin L)
  | k+1, i => match (i : (outgoingWith (cfamily L N k).toFamily
      (shells (cfamily L N k) (cut (k+1))) (cut (k+1)) N).Label) with
    | .inl i => anchor L N k i.val
    | .inr ⟨_,c⟩ => anchor L N k c.val.1

/-- The anchor of an atom: the anchor of the label it was installed from. -/
def atomAnchor (L N : ℕ) : (k : ℕ) → (cfamily L N k).atoms.Label → Fin L
  | 0, Y => Empty.elim (Y : Empty)
  | k+1, Y => match (Y : (atomsNext (cfamily L N k) (cut (k+1))).Label) with
    | .inl Y => atomAnchor L N k Y
    | .inr i => anchor L N k i.val

/-- The anchor lies in the declared interval. -/
theorem anchor_mem (k : ℕ) (i : (cfamily L N k).Label) :
    (cfamily L N k).left i ≤ (anchor L N k i).val ∧
      (anchor L N k i).val ≤ (cfamily L N k).right i := by
  induction k with
  | zero =>
    have := (i : Fin L).isLt
    change (i : Fin L).val - 1 ≤ (i : Fin L).val ∧
      (i : Fin L).val ≤ min ((i : Fin L).val + 1) (L - 1)
    omega
  | succ k ih =>
    rcases i with i | ⟨j,c⟩
    · exact ih i.val
    · have h := ih c.val.1
      have lo : keyLeft (cfamily L N k) _ (shellLeft (cfamily L N k) (cut (k+1))) (j.val+1) c ≤
          (cfamily L N k).left c.val.1 := min'_le _ _ (mem_insert_self _ _)
      have hi : (cfamily L N k).right c.val.1 ≤
          keyRight (cfamily L N k) _ (shellRight (cfamily L N k) (cut (k+1))) (j.val+1) c :=
        le_max' _ _ (mem_insert_self _ _)
      exact ⟨lo.trans h.1, h.2.trans hi⟩

theorem atomAnchor_mem (k : ℕ) (Y : (cfamily L N k).atoms.Label) :
    (cfamily L N k).atomLeft Y ≤ (atomAnchor L N k Y).val ∧
      (atomAnchor L N k Y).val ≤ (cfamily L N k).atomRight Y := by
  induction k with
  | zero => exact Empty.elim (Y : Empty)
  | succ k ih =>
    rcases Y with Y | i
    · exact ih Y
    · exact anchor_mem k i.val

/-! ## Live labels -/

/-- The connector is an atom satisfying `la` whose interval contains `x` and `y`. -/
def Sp (F : CFamily L) (la : F.atoms.Label → Prop) (x y : ℕ) : Con F → Prop
  | none => False
  | some A => la A ∧ F.atomLeft A ≤ x ∧ y ≤ F.atomRight A

/-- A live shell index of a principal with interval `[l, r]`: every connector
is a live atom containing the restored site and a site of `[l, r]`. -/
def LiveIdx (F : CFamily L) (la : F.atoms.Label → Prop) (l r : ℕ) {m n : ℕ} :
    ShellIdx (Con F) m n → Prop
  | .inl _ => True
  | .inr (.inl (x, Y)) => Sp F la x.val l Y
  | .inr (.inr (.inl (k, Y))) => Sp F la r (r + k.val + 1) Y
  | .inr (.inr (.inr (.inl (x, k, Y)))) => Sp F la x.val (r + k.val + 1) Y
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) =>
      Sp F la x.val l Y ∧ Sp F la r (r + k.val + 1) Y'
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) =>
      Sp F la x.val l Y ∧ Sp F la r (r + k.val + 1) Y'

def LiveShell (F : CFamily L) (hi : ℕ) (lv : F.Label → Prop) (la : F.atoms.Label → Prop)
    (p : (shells F hi).Label) : Prop :=
  lv p.1.val ∧ LiveIdx F la (F.left p.1.val) (F.right p.1.val) p.2

/-- A predicate on labels and one on atoms. -/
structure LivePair (F : CFamily L) where
  lab : F.Label → Prop
  atom : F.atoms.Label → Prop

/-- One rotation of the live predicates. -/
def liveNext (F : CFamily L) (hi N : ℕ) (P : LivePair F) : LivePair (cnext F hi N) where
  lab
    | .inl i => P.lab i.val
    | .inr ⟨j,c⟩ => P.lab c.val.1 ∧ (∀ q ∈ c.val.2, LiveShell F hi P.lab P.atom q) ∧
        (cnext F hi N).right (.inr ⟨j,c⟩) + 1 ≤
          (cnext F hi N).left (.inr ⟨j,c⟩) + 3 * (cnext F hi N).degree (.inr ⟨j,c⟩)
  atom
    | .inl Y => P.atom Y
    | .inr i => P.lab i.val

def livePair (L N : ℕ) : (k : ℕ) → LivePair (cfamily L N k)
  | 0 => ⟨fun _ => True, fun _ => False⟩
  | k+1 => liveNext (cfamily L N k) (cut (k+1)) N (livePair L N k)

/-- **Live labels**, independent of the sample. -/
def Live (L N k : ℕ) (i : (cfamily L N k).Label) : Prop := (livePair L N k).lab i

/-- **Live atoms**, independent of the sample. -/
def LiveAtom (L N k : ℕ) (Y : (cfamily L N k).atoms.Label) : Prop := (livePair L N k).atom Y

/-- Live labels and live atoms have at most three sites per unit of degree. -/
theorem live_span_both (L N k : ℕ) :
    (∀ i, Live L N k i → (cfamily L N k).right i + 1 ≤
      (cfamily L N k).left i + 3 * (cfamily L N k).degree i) ∧
    (∀ Y, LiveAtom L N k Y → (cfamily L N k).atomRight Y + 1 ≤
      (cfamily L N k).atomLeft Y + 3 * (cfamily L N k).atoms.degree Y) := by
  induction k with
  | zero =>
    refine ⟨fun i _ => ?_, fun Y => Empty.elim (Y : Empty)⟩
    change min ((i : Fin L).val + 1) (L - 1) + 1 ≤ (i : Fin L).val - 1 + 3 * 1
    omega
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) h
      · exact ih.1 i.val h
      · exact h.2.2
    · rintro (Y | i) h
      · exact ih.2 Y h
      · exact ih.1 i.val h

theorem live_span (L N k : ℕ) (i : (cfamily L N k).Label) (h : Live L N k i) :
    (cfamily L N k).right i + 1 ≤ (cfamily L N k).left i + 3 * (cfamily L N k).degree i :=
  (live_span_both L N k).1 i h

theorem liveAtom_span (L N k : ℕ) (Y : (cfamily L N k).atoms.Label) (h : LiveAtom L N k Y) :
    (cfamily L N k).atomRight Y + 1 ≤
      (cfamily L N k).atomLeft Y + 3 * (cfamily L N k).atoms.degree Y :=
  (live_span_both L N k).2 Y h

/-! ## A nonzero row forces a live label -/

private theorem ch_zero {C : Type} [Fintype C] {e : C → Config L → ℝ} {a t : Config L} {c : C}
    (zero : ∀ s, e c s = 0) :
    (∀ x r, lch e a t c x r = 0) ∧ (∀ l r, rch e a t c l r = 0) := by
  constructor <;> intros <;> simp [lch, rch, dc, gap, zero]

section Step
variable {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}

/-- A shell with a nonzero row is live. -/
theorem shell_live (hG : Good ω o F X) (hi : ℕ) (P : LivePair F)
    (hl : ∀ i, (∃ t, X.rows i t ≠ 0) → P.lab i)
    (ha : ∀ Y, (∃ t, X.atomRows Y t ≠ 0) → P.atom Y)
    (q : (shells F hi).Label) (ne : ∃ t, shellRows F hi X q t ≠ 0) :
    LiveShell F hi P.lab P.atom q := by
  obtain ⟨t, ht⟩ := ne
  obtain ⟨i, σ⟩ := q
  have hn : X.rows i.val t ≠ 0 := fun h => ht (by simp [shellRows, shell, h])
  have hc : coef X.con (F.flip i.val) (F.left i.val) (F.right i.val) t σ ≠ 0 :=
    fun h => ht (by simp [shellRows, shell, h])
  refine ⟨hl _ ⟨t, hn⟩, ?_⟩
  have mask : maskSites (F.flip i.val) ⊆ seg (F.left i.val) (F.right i.val) :=
    (sub_pad _ 1).trans (hG.buffer _)
  have atomOf : ∀ Y : Con F, (¬∀ s, X.con Y s = 0) →
      Geo (F.flip i.val) (conDeg F) (conLeft F) (conRight F) Y →
      ∃ A, Y = some A ∧ P.atom A ∧ F.atomLeft A ≤ F.right i.val ∧
        F.left i.val ≤ F.atomRight A := by
    rintro (_ | A) ne ⟨⟨m, hm, h1, h2⟩, sp⟩
    · exact absurd sp (by simp [conDeg, conLeft, conRight])
    · have := mem_seg.mp (mask hm)
      have h1' : F.atomLeft A ≤ m.val := h1
      have h2' : m.val ≤ F.atomRight A := h2
      refine ⟨A, rfl, ha A ?_, by omega, by omega⟩
      by_contra zero
      simp only [ne_eq, not_exists, not_not] at zero
      exact ne zero
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · trivial
  · have ne' : lch X.con (F.flip i.val) t Y x.val (F.right i.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨h1, _, g⟩ := lch_geo (con_ok hG hi i Y) x.isLt le_rfl ne'
    obtain ⟨A, rfl, lA, _, h4⟩ := atomOf Y (fun z => ne' ((ch_zero z).1 _ _)) g
    exact ⟨lA, h1, h4⟩
  · have ne' : rch X.con (F.flip i.val) t Y (F.left i.val) (F.right i.val + k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨_, h2, g⟩ := rch_geo (con_ok hG hi i Y) le_rfl (by omega) ne'
    obtain ⟨A, rfl, lA, h3, _⟩ := atomOf Y (fun z => ne' ((ch_zero z).2 _ _)) g
    exact ⟨lA, h3, h2⟩
  · have ne' : rch X.con (F.flip i.val) t Y x.val (F.right i.val + k.val) -
        rch X.con (F.flip i.val) t Y (x.val+1) (F.right i.val + k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := bridge_geo (con_ok hG hi i Y) x.isLt (by omega) ne'
    obtain ⟨A, rfl, lA, _, _⟩ := atomOf Y
      (fun z => ne' (by rw [(ch_zero z).2, (ch_zero z).2, sub_self])) g
    exact ⟨lA, h1, h2⟩
  · have ne₁ : lch X.con (F.flip i.val) t Y x.val (F.right i.val + k.val + 1) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    have ne₂ : rch X.con (F.flip i.val) t Y' (x.val+1) (F.right i.val + k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨h1, _, g⟩ := lch_geo (con_ok hG hi i Y) x.isLt (by omega) ne₁
    obtain ⟨_, h2, g'⟩ := rch_geo (con_ok hG hi i Y') (by have := x.isLt; omega) (by omega) ne₂
    obtain ⟨A, rfl, lA, _, h4⟩ := atomOf Y (fun z => ne₁ ((ch_zero z).1 _ _)) g
    obtain ⟨B, rfl, lB, h3, _⟩ := atomOf Y' (fun z => ne₂ ((ch_zero z).2 _ _)) g'
    exact ⟨⟨lA, h1, h4⟩, ⟨lB, h3, h2⟩⟩
  · have ne₁ : lch X.con (F.flip i.val) t Y x.val (F.right i.val + k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    have ne₂ : rch X.con (F.flip i.val) t Y' (x.val+1) (F.right i.val + k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨h1, _, g⟩ := lch_geo (con_ok hG hi i Y) x.isLt (by omega) ne₁
    obtain ⟨_, h2, g'⟩ := rch_geo (con_ok hG hi i Y') (by have := x.isLt; omega) (by omega) ne₂
    obtain ⟨A, rfl, lA, _, h4⟩ := atomOf Y (fun z => ne₁ ((ch_zero z).1 _ _)) g
    obtain ⟨B, rfl, lB, h3, _⟩ := atomOf Y' (fun z => ne₂ ((ch_zero z).2 _ _)) g'
    exact ⟨⟨lA, h1, h4⟩, ⟨lB, h3, h2⟩⟩

end Step

theorem nonzero_live_both (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    (∀ i, (∃ t, (csnapshot γ ω o L N k).rows i t ≠ 0) → Live L N k i) ∧
    (∀ Y, (∃ t, (csnapshot γ ω o L N k).atomRows Y t ≠ 0) → LiveAtom L N k Y) := by
  induction k with
  | zero => exact ⟨fun _ _ => trivial, fun Y => Empty.elim (Y : Empty)⟩
  | succ k ih =>
    have hG := good γ ω o L N k
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) ⟨t, ne⟩
      · exact ih.1 i.val ⟨t, ne⟩
      · have kn := key_nonzero (shells_pieces hG (cut (k+1)))
          (fun i => weight (accepted (cfamily L N k).toFamily (cut (k+1)) i) (j.val+1)) _ c t ne
        exact ⟨ih.1 _ kn.1,
          fun q hq => shell_live hG _ (livePair L N k) ih.1 ih.2 q (kn.2.1 q hq),
          (good γ ω o L N (k+1)).span (.inr ⟨j,c⟩) ⟨t, ne⟩⟩
    · rintro (Y | i) ne
      · exact ih.2 Y ne
      · exact ih.1 i.val ne

/-- **A label whose row is nonzero at some sample and configuration is live.** -/
theorem live_of_nonzero (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) (i : (cfamily L N k).Label)
    (t : Config L) (ne : (csnapshot γ ω o L N k).rows i t ≠ 0) : Live L N k i :=
  (nonzero_live_both γ ω o L N k).1 i ⟨t, ne⟩

/-- **An atom whose row is nonzero at some sample and configuration is live.** -/
theorem liveAtom_of_nonzero (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ)
    (Y : (cfamily L N k).atoms.Label) (t : Config L)
    (ne : (csnapshot γ ω o L N k).atomRows Y t ≠ 0) : LiveAtom L N k Y :=
  (nonzero_live_both γ ω o L N k).2 Y ⟨t, ne⟩

/-! ## Degrees of atoms -/

/-- Every atom present at rotation `k` has degree below `cut k`. -/
theorem atom_degree_lt (L N k : ℕ) (Y : (cfamily L N k).atoms.Label) :
    (cfamily L N k).atoms.degree Y < cut k := by
  induction k with
  | zero => exact Empty.elim (Y : Empty)
  | succ k ih =>
    rcases Y with Y | i
    · exact (ih Y).trans_le (cut_mono k)
    · exact i.property.1

theorem conDeg_lt (L N k : ℕ) (c : Con (cfamily L N k)) : conDeg (cfamily L N k) c < cut k := by
  rcases c with _ | A
  · exact cut_pos k
  · exact atom_degree_lt L N k A

theorem idx_conDeg_lt (L N k : ℕ) {m n : ℕ} (σ : ShellIdx (Con (cfamily L N k)) m n) :
    σ.conDeg (conDeg (cfamily L N k)) < 2 * cut k := by
  have h := conDeg_lt L N k
  have pos := cut_pos k
  rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩ <;>
    simp only [ShellIdx.conDeg]
  · omega
  · have := h Y; omega
  · have := h Y; omega
  · have := h Y; omega
  · have := h Y; have := h Y'; omega
  · have := h Y; have := h Y'; omega

/-! ## Sites near a point -/

def nearSites (L : ℕ) (y r : ℕ) : Finset (Fin L) :=
  univ.filter fun z : Fin L => y ≤ z.val + r ∧ z.val ≤ y + r

theorem mem_nearSites {y r : ℕ} {z : Fin L} :
    z ∈ nearSites L y r ↔ y ≤ z.val + r ∧ z.val ≤ y + r := by
  simp [nearSites]

theorem nearSites_card (y r : ℕ) : (nearSites L y r).card ≤ 2*r+1 := by
  have h := card_le_card_of_injOn (fun z : Fin L => z.val) (s := nearSites L y r)
    (t := Icc (y - r) (y + r)) (fun z hz => by
      have := mem_nearSites.mp hz
      simp only [coe_Icc, Set.mem_Icc]
      omega) (fun _ _ _ _ eq => Fin.ext eq)
  rw [Nat.card_Icc] at h
  omega

private theorem near_count {ι : Type*} [DecidableEq ι] (y r : ℕ) (S : Fin L → Finset ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z, ((S z).card : ℝ) ≤ b) :
    ((((nearSites L y r).biUnion S).card : ℕ) : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ z ∈ nearSites L y r, ((S z).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := nearSites L y r) (t := S))
    _ ≤ ∑ _z ∈ nearSites L y r, b := sum_le_sum fun z _ => h z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearSites_card (L := L) y r) hb

/-! ## The counted sets -/

/-- Live labels of rotation `k` with degree `d` and anchor `z`. -/
def liveRooted (L N k d : ℕ) (z : Fin L) : Finset (cfamily L N k).Label :=
  univ.filter fun i => (cfamily L N k).degree i = d ∧ anchor L N k i = z ∧ Live L N k i

/-- Live atoms of rotation `k` with degree `d` and anchor `z`. -/
def liveAtoms (L N k d : ℕ) (z : Fin L) : Finset (cfamily L N k).atoms.Label :=
  univ.filter fun Y => (cfamily L N k).atoms.degree Y = d ∧ atomAnchor L N k Y = z ∧
    LiveAtom L N k Y

theorem mem_liveRooted {k d : ℕ} {z : Fin L} {i : (cfamily L N k).Label} :
    i ∈ liveRooted L N k d z ↔
      (cfamily L N k).degree i = d ∧ anchor L N k i = z ∧ Live L N k i := by
  simp [liveRooted]

theorem mem_liveAtoms {k d : ℕ} {z : Fin L} {Y : (cfamily L N k).atoms.Label} :
    Y ∈ liveAtoms L N k d z ↔
      (cfamily L N k).atoms.degree Y = d ∧ atomAnchor L N k Y = z ∧ LiveAtom L N k Y := by
  simp [liveAtoms]

/-! ## Connectors through a site -/

/-- Connectors of degree `m` that are the bare energy or a live atom whose
interval contains the site `y`. -/
def conSet (L N k y m : ℕ) : Finset (Con (cfamily L N k)) :=
  univ.filter fun c => conDeg (cfamily L N k) c = m ∧ ∀ A, c = some A →
    LiveAtom L N k A ∧ (cfamily L N k).atomLeft A ≤ y ∧ y ≤ (cfamily L N k).atomRight A

private theorem mem_conSet_none (k y : ℕ) : (none : Con (cfamily L N k)) ∈ conSet L N k y 0 :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun _ h => by cases h⟩

private theorem mem_conSet_some {k y : ℕ} {A : (cfamily L N k).atoms.Label}
    (lA : LiveAtom L N k A) (h1 : (cfamily L N k).atomLeft A ≤ y)
    (h2 : y ≤ (cfamily L N k).atomRight A) :
    (some A : Con (cfamily L N k)) ∈ conSet L N k y ((cfamily L N k).atoms.degree A) :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun B h => by
    cases Option.some.inj h
    exact ⟨lA, h1, h2⟩⟩

private theorem conSet_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (y m : ℕ) :
    ((conSet L N k y m).card : ℝ) ≤ (6*m+2)*a^m := by
  have sub : conSet L N k y m ⊆
      insert none (((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image some) := by
    rintro (_ | A) hc
    · exact mem_insert_self _ _
    · obtain ⟨deg, live⟩ := (mem_filter.mp hc).2
      obtain ⟨lA, h1, h2⟩ := live A rfl
      have an := atomAnchor_mem k A
      have sp := liveAtom_span L N k A lA
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_biUnion.mpr
        ⟨atomAnchor L N k A, mem_nearSites.mpr (by omega), mem_liveAtoms.mpr ⟨deg', rfl, lA⟩⟩))
  have c1 := (card_le_card sub).trans (card_insert_le _ _)
  have c2 : ((((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image
      (some : _ → Con (cfamily L N k))).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m :=
    (Nat.cast_le.mpr card_image_le).trans
      (near_count y (3*m) _ (by positivity) (oldA m))
  have one : (1:ℝ) ≤ a^m := one_le_pow₀ a1
  have c3 : ((conSet L N k y m).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m + 1 := by
    have : ((conSet L N k y m).card : ℝ) ≤ ((((nearSites L y (3*m)).biUnion
        (liveAtoms L N k m)).image (some : _ → Con (cfamily L N k))).card + 1 : ℕ) := by
      exact_mod_cast c1
    push_cast at this ⊢
    push_cast at c2
    linarith
  push_cast at c3
  nlinarith

/-! ## Live shell indices of one principal -/

/-- The polynomial in front of the count of live shell indices. -/
def shellPoly (M : ℕ) : ℝ := 6*(3*M+1)^2*(M*(6*M+2)^2)

theorem shellPoly_nonneg (M : ℕ) : 0 ≤ shellPoly M := by unfold shellPoly; positivity

/-- Live shell indices of connector degree `m` of the label `i`. -/
def liveShellIdx (L N k : ℕ) (i : (cfamily L N k).Label) (m : ℕ) :
    Finset (ShellIdx (Con (cfamily L N k)) ((cfamily L N k).left i)
      (L-1-(cfamily L N k).right i)) :=
  univ.filter fun σ => LiveIdx (cfamily L N k) (LiveAtom L N k) ((cfamily L N k).left i)
    ((cfamily L N k).right i) σ ∧ σ.conDeg (conDeg (cfamily L N k)) = m

private def enc {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    ShellIdx C m n → Fin 6 × ℕ × ℕ × C × C
  | .inl _ => (0, l, 0, c0, c0)
  | .inr (.inl (x, Y)) => (1, x.val, 0, Y, c0)
  | .inr (.inr (.inl (k, Y))) => (2, l, k.val, c0, Y)
  | .inr (.inr (.inr (.inl (x, k, Y)))) => (3, x.val, k.val, Y, c0)
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) => (4, x.val, k.val, Y, Y')
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) => (5, x.val, k.val, Y, Y')

private theorem enc_injective {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    Function.Injective (enc (m := m) (n := n) l c0) := by
  intro σ σ' h
  rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩ <;>
    rcases σ' with _ | ⟨x', Z⟩ | ⟨κ', Z⟩ | ⟨x', κ', Z⟩ | ⟨x', κ', Z, Z'⟩ | ⟨x', κ', Z, Z'⟩ <;>
    simp [enc, Fin.val_inj] at h ⊢ <;> exact h

private theorem sp_cases {F : CFamily L} {la : F.atoms.Label → Prop} {x y : ℕ} {Y : Con F}
    (h : Sp F la x y Y) : ∃ A, Y = some A ∧ la A ∧ F.atomLeft A ≤ x ∧ y ≤ F.atomRight A := by
  rcases Y with _ | A
  · exact h.elim
  · exact ⟨A, rfl, h⟩

/-- A label has at most `shellPoly M · a^m` live shell indices of connector
degree `m < M`, if live atoms are counted by `a`. -/
private theorem idx_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m)
    {l r nn : ℕ} (hlr : l ≤ r) {m M : ℕ} (hM : m < M)
    (S : Finset (ShellIdx (Con (cfamily L N k)) l nn))
    (hS : ∀ σ ∈ S, LiveIdx (cfamily L N k) (LiveAtom L N k) l r σ ∧
      σ.conDeg (conDeg (cfamily L N k)) = m) :
    (S.card : ℝ) ≤ shellPoly M * a^m := by
  let pairs : Finset (Con (cfamily L N k) × Con (cfamily L N k)) :=
    (range (m+1)).biUnion fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)
  let target : Finset (Fin 6 × ℕ × ℕ × Con (cfamily L N k) × Con (cfamily L N k)) :=
    univ ×ˢ Icc (l - 3*M) l ×ˢ range (3*M+1) ×ˢ pairs
  have put : ∀ (kind : Fin 6) (x κ : ℕ) (Y Y' : Con (cfamily L N k)) (m1 : ℕ),
      l ≤ x + 3*M → x ≤ l →
      κ ≤ 3*M → m1 ≤ m → Y ∈ conSet L N k l m1 → Y' ∈ conSet L N k r (m - m1) →
      (kind, x, κ, Y, Y') ∈ target := by
    intro kind x κ Y Y' m1 h1 h2 h3 h4 h5 h6
    simp only [target, pairs, mem_product, mem_univ, mem_Icc, mem_range, mem_biUnion, true_and]
    exact ⟨⟨by omega, h2⟩, by omega, m1, by omega, h5, h6⟩
  have sp := liveAtom_span L N k
  have maps : ∀ σ ∈ S, enc l (none : Con (cfamily L N k)) σ ∈ target := by
    intro σ hσ
    obtain ⟨live, deg⟩ := hS σ hσ
    rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩
    · have deg' : 0 = m := deg
      refine put 0 l 0 none none 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [← deg']
      exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 1 x.val 0 (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) h2
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      refine put 2 l κ.val none (some A) 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [Nat.sub_zero, ← deg']
      exact mem_conSet_some lA h1 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 3 x.val κ.val (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) (by omega)
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 4 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega) (by omega)
        (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 5 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega) (by omega)
        (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
  have inj := card_le_card_of_injOn (enc l (none : Con (cfamily L N k))) maps
    (fun _ _ _ _ eq => enc_injective l none eq)
  have a0 : 0 ≤ a := by linarith
  have M1 : (m:ℝ) + 1 ≤ M := by exact_mod_cast hM
  have pairsCard : (pairs.card : ℝ) ≤ M*(6*M+2)^2*a^m := by
    have each (m1 : ℕ) (h1 : m1 ∈ range (m+1)) :
        (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) ≤ (6*M+2)^2*a^m := by
      have le : m1 ≤ m := Nat.lt_succ_iff.mp (mem_range.mp h1)
      have b1 := conSet_card a1 oldA l m1
      have b2 := conSet_card a1 oldA r (m - m1)
      have e1 : (6*(m1:ℝ)+2) ≤ 6*M+2 := by
        have : (m1:ℝ) ≤ m := by exact_mod_cast le
        linarith
      have e2 : (6*((m - m1 : ℕ):ℝ)+2) ≤ 6*M+2 := by
        have : ((m - m1 : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m m1
        linarith
      rw [card_product, Nat.cast_mul]
      calc
        _ ≤ ((6*M+2)*a^m1) * ((6*M+2)*a^(m - m1)) :=
          mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right e1 (pow_nonneg a0 _)))
            (b2.trans (mul_le_mul_of_nonneg_right e2 (pow_nonneg a0 _)))
            (Nat.cast_nonneg _) (by positivity)
        _ = (6*M+2)^2*(a^m1*a^(m - m1)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' le]
    calc
      (pairs.card : ℝ) ≤ ∑ m1 ∈ range (m+1),
          (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range (m+1))
          (t := fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)))
      _ ≤ ∑ _m1 ∈ range (m+1), (6*M+2)^2*a^m := sum_le_sum each
      _ = ((m:ℝ)+1)*((6*M+2)^2*a^m) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ M*((6*M+2)^2*a^m) := mul_le_mul_of_nonneg_right M1 (by positivity)
      _ = _ := by ring
  have iccCard : ((Icc (l - 3*M) l).card : ℝ) ≤ 3*M+1 := by
    have : (Icc (l - 3*M) l).card ≤ 3*M+1 := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast this
  have targetCard : (target.card : ℝ) =
      6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := by
    simp only [target, card_product, card_univ, Fintype.card_fin, card_range]
    push_cast
    ring
  calc
    (S.card : ℝ) ≤ target.card := by exact_mod_cast inj
    _ = 6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := targetCard
    _ ≤ 6 * ((3*M+1) * ((3*M+1) * (M*(6*M+2)^2*a^m))) := by
      gcongr
    _ = shellPoly M * a^m := by unfold shellPoly; ring

/-! ## The shells near an anchor -/

private abbrev Sh (L N k : ℕ) := shells (cfamily L N k) (cut (k+1))
private abbrev Birth (L N k : ℕ) (j : Fin N) :=
  (layer (Sh L N k) (cfamily L N k).toFamily (j.val+1)).Label

/-- Live shells whose principal is anchored within `3n` of `z`. -/
private def nearShells (L N k n : ℕ) (z : Fin L) : Finset (Sh L N k).Label :=
  univ.filter fun q => LiveShell (cfamily L N k) (cut (k+1)) (Live L N k) (LiveAtom L N k) q ∧
    anchor L N k q.1.val ∈ nearSites L z.val (3*n)

/-- The factor of the shells in the count of child types at rotation `k+1`. -/
def polyK (k : ℕ) : ℝ := ((2*cut k : ℕ) : ℝ) * shellPoly (2*cut k)

theorem polyK_nonneg (k : ℕ) : 0 ≤ polyK k :=
  mul_nonneg (Nat.cast_nonneg _) (shellPoly_nonneg _)

private theorem types_count {k n : ℕ} (hn : 1 ≤ n) (z : Fin L) {a : ℝ} (a1 : 1 ≤ a)
    (old : ∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ a^m)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (g : ℕ) :
    ((univ.filter (fun t : ↥(nearShells L N k n z) => (Sh L N k).degree t.val = g)).card : ℝ)
      ≤ (7*n*polyK k)*a^g := by
  have a0 : 0 ≤ a := by linarith
  let M := 2*cut k
  let PS (m : ℕ) : Finset (Principal (cfamily L N k) (cut (k+1))) :=
    univ.filter fun i => Live L N k i.val ∧ anchor L N k i.val ∈ nearSites L z.val (3*n) ∧
      (cfamily L N k).degree i.val + m = g
  let IS (m : ℕ) (i : Principal (cfamily L N k) (cut (k+1))) :=
    liveShellIdx L N k i.val m
  have inj := card_le_card_of_injOn (s := univ.filter (fun t : ↥(nearShells L N k n z) =>
      (Sh L N k).degree t.val = g))
    (t := ((range M).biUnion fun m => (PS m).sigma (IS m) : Finset (Sh L N k).Label))
    (fun t => t.val) (fun t ht => by
      obtain ⟨⟨lv, li⟩, near⟩ := (mem_filter.mp t.property).2
      have deg : (cfamily L N k).degree t.val.1.val +
          t.val.2.conDeg (conDeg (cfamily L N k)) = g := (mem_filter.mp ht).2
      refine mem_biUnion.mpr ⟨t.val.2.conDeg (conDeg (cfamily L N k)),
        mem_range.mpr (idx_conDeg_lt L N k _), mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, lv, near, deg⟩
      · exact mem_filter.mpr ⟨mem_univ _, li, rfl⟩)
    (fun _ _ _ _ eq => Subtype.ext eq)
  have psCard (m : ℕ) (hm : m ≤ g) : ((PS m).card : ℝ) ≤ (7*n)*a^(g-m) := by
    have inj' := card_le_card_of_injOn (s := PS m)
      (t := (nearSites L z.val (3*n)).biUnion (liveRooted L N k (g-m))) (fun i => i.val)
      (fun i hi => by
        obtain ⟨lv, near, deg⟩ := (mem_filter.mp hi).2
        have deg' : (cfamily L N k).degree i.val + m = g := deg
        have dg : (cfamily L N k).degree i.val = g - m := by omega
        exact mem_biUnion.mpr ⟨_, near, mem_liveRooted.mpr ⟨dg, rfl, lv⟩⟩)
      (fun _ _ _ _ eq => Subtype.ext eq)
    have h := ((Nat.cast_le (α := ℝ)).mpr inj').trans
      (near_count z.val (3*n) _ (pow_nonneg a0 _) (old (g-m)))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg a0 _))
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have each (m : ℕ) (hm : m ∈ range M) :
      ((((PS m).sigma (IS m)).card : ℕ) : ℝ) ≤ (7*n)*shellPoly M*a^g := by
    have rhs0 : 0 ≤ (7*n)*shellPoly M*a^g := by
      have := shellPoly_nonneg M
      positivity
    rw [card_sigma, Nat.cast_sum]
    by_cases le : m ≤ g
    · calc
        _ ≤ ∑ _i ∈ PS m, shellPoly M * a^m := sum_le_sum fun i _ => by
          have o := anchor_mem k i.val
          exact idx_card a1 oldA (o.1.trans o.2) (mem_range.mp hm) (IS m i)
            (fun σ hσ => (mem_filter.mp hσ).2)
        _ = (PS m).card * (shellPoly M * a^m) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((7*n)*a^(g-m)) * (shellPoly M * a^m) :=
          mul_le_mul_of_nonneg_right (psCard m le)
            (mul_nonneg (shellPoly_nonneg M) (pow_nonneg a0 _))
        _ = (7*n)*shellPoly M*(a^(g-m)*a^m) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel le]
    · have empty : PS m = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i _ h
        have := h.2.2
        omega
      rw [empty, sum_empty]
      exact rhs0
  calc
    _ ≤ ((((range M).biUnion fun m => (PS m).sigma (IS m) :
        Finset (Sh L N k).Label).card : ℕ) : ℝ) := by exact_mod_cast inj
    _ ≤ ∑ m ∈ range M, ((((PS m).sigma (IS m)).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _m ∈ range M, (7*n)*shellPoly M*a^g := sum_le_sum each
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      unfold polyK
      ring

/-! ## One rotation of the anchored count -/

private theorem unpack_length {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨_,w⟩ := w
    exact congrArg Nat.succ (ih w)

private theorem arity {k : ℕ} (j : Fin N) (c : Birth L N k j) : c.val.2.card = j.val+1 := by
  obtain ⟨w,_,hw⟩ := mem_image.mp c.property
  rw [← hw]
  change (unpack (j.val+1) w).2.length = j.val+1
  exact unpack_length _ w

private theorem birth_mem {k n : ℕ} {z : Fin L} {j : Fin N} {c : Birth L N k j}
    (h : (Sum.inr ⟨j,c⟩ : (cfamily L N (k+1)).Label) ∈ liveRooted L N (k+1) n z) :
    c.val.1 ∈ liveRooted L N k ((cfamily L N k).degree c.val.1) z ∧
    (∀ q ∈ c.val.2, q ∈ nearShells L N k n z) ∧
    (cfamily L N k).degree c.val.1 + (c.val.2.map (Sh L N k).degree).sum = n ∧
    (cfamily L N k).degree c.val.1 < n ∧ 2*cut k ≤ n := by
  obtain ⟨deg, anchorEq, seedLive, shellsLive, span⟩ := mem_liveRooted.mp h
  have layerEq : (cfamily L N k).degree c.val.1 + (c.val.2.map (Sh L N k).degree).sum = n :=
    deg
  change anchor L N k c.val.1 = z at anchorEq
  have span' : keyRight (cfamily L N k) (Sh L N k) (shellRight (cfamily L N k) (cut (k+1)))
      (j.val+1) c + 1 ≤ keyLeft (cfamily L N k) (Sh L N k)
        (shellLeft (cfamily L N k) (cut (k+1))) (j.val+1) c +
      3 * ((cfamily L N k).degree c.val.1 + (c.val.2.map (Sh L N k).degree).sum) := span
  have size := layer_lower (Sh L N k) (cfamily L N k).toFamily
    (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k)) (clower L N k) (j.val+1) c
  have size' : (j.val+1+1)*cut k ≤
      (cfamily L N k).degree c.val.1 + (c.val.2.map (Sh L N k).degree).sum := size
  refine ⟨mem_liveRooted.mpr ⟨rfl, anchorEq, seedLive⟩, ?_, layerEq, ?_, ?_⟩
  · intro q hq
    have lo : keyLeft (cfamily L N k) (Sh L N k) (shellLeft (cfamily L N k) (cut (k+1)))
        (j.val+1) c ≤ shellLeft (cfamily L N k) (cut (k+1)) q :=
      min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq)))
    have hi : shellRight (cfamily L N k) (cut (k+1)) q ≤ keyRight (cfamily L N k) (Sh L N k)
        (shellRight (cfamily L N k) (cut (k+1))) (j.val+1) c :=
      le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq)))
    have slo : keyLeft (cfamily L N k) (Sh L N k) (shellLeft (cfamily L N k) (cut (k+1)))
        (j.val+1) c ≤ (cfamily L N k).left c.val.1 := min'_le _ _ (mem_insert_self _ _)
    have shi : (cfamily L N k).right c.val.1 ≤ keyRight (cfamily L N k) (Sh L N k)
        (shellRight (cfamily L N k) (cut (k+1))) (j.val+1) c := le_max' _ _ (mem_insert_self _ _)
    have w := window_in (r₀ := (cfamily L N k).right q.1.val) q.2 le_rfl
    have w1 : shellLeft (cfamily L N k) (cut (k+1)) q ≤ (cfamily L N k).left q.1.val := w.1
    have w2 : (cfamily L N k).right q.1.val ≤ shellRight (cfamily L N k) (cut (k+1)) q := w.2
    have aq := anchor_mem k q.1.val
    have as := anchor_mem k c.val.1
    rw [anchorEq] at as
    exact mem_filter.mpr ⟨mem_univ _, shellsLive q hq, mem_nearSites.mpr (by omega)⟩
  · have card := arity j c
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < c.val.2.card)
    have pos : 1 ≤ (Sh L N k).degree q :=
      (cut_pos k).trans (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) q)
    have le := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (Sh L N k).degree hq)
    omega
  · have : 2*cut k ≤ (j.val+1+1)*cut k := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem multiplicities {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (m : Multiset ι) (near : ∀ a ∈ m, a ∈ T) (pos : ∀ i ∈ T, 1 ≤ d i) :
    (fun i : ↥T => m.count i.val) ∈ multisets (fun i : ↥T => d i.val) (m.map d).sum := by
  have eq : ∑ i : ↥T, m.count i.val * d i.val = (m.map d).sum := by
    calc
      _ = ∑ i ∈ T, m.count i * d i := Finset.sum_attach T _
      _ = ∑ i ∈ m.toFinset, m.count i * d i := (sum_subset
        (fun i hi => near i (Multiset.mem_toFinset.mp hi))
        (fun i _ miss => by
          simp [Multiset.count_eq_zero.mpr (fun h => miss (Multiset.mem_toFinset.mpr h))])).symm
      _ = _ := by simpa using (Finset.sum_multiset_map_count m d).symm
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),eq⟩
  have single := single_le_sum (s := (univ : Finset T)) (f := fun j => m.count j.val * d j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [eq] at single
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (pos _ i.property)).trans single)

/-- One rotation of the anchored count of live labels. A new live key is
encoded by its seed and the multiplicities of its shells among the live
shells whose principal is anchored within three times the degree. -/
theorem live_step (L N k : ℕ) {a s : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s)
    (old : ∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ a^m)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (z : Fin L) (n : ℕ) :
    ((liveRooted L N (k+1) n z).card : ℝ) ≤ (liveRooted L N k n z).card +
      if 2*cut k ≤ n then ∑ b ∈ range n, ((liveRooted L N k b z).card : ℝ) *
        (a^(n-b)*Real.exp (s*((n-b : ℕ) : ℝ)) *
          Real.exp ((2*7*polyK k*(Real.exp (-s*cut k)/(1-Real.exp (-s))))*n))
        else 0 := by
  classical
  let T := nearShells L N k n z
  let G := Sh L N k
  let F := (cfamily L N k).toFamily
  let d (i : ↥T) := G.degree i.val
  let encode : (cfamily L N (k+1)).Label → F.Label ⊕ (F.Label × (↥T → ℕ))
    | .inl i => .inl i.val
    | .inr ⟨_,c⟩ => .inr (c.val.1,fun t => c.val.2.count t.val)
  let S := liveRooted L N (k+1) n z
  let target := (liveRooted L N k n z).disjSum (if 2*cut k ≤ n then
    (range n).biUnion (fun b => (liveRooted L N k b z) ×ˢ multisets d (n-b)) else ∅)
  have maps : ∀ i ∈ S, encode i ∈ target := by
    rintro (i|⟨j,c⟩) hi
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    · obtain ⟨seed,near,total,lt,large⟩ := birth_mem hi
      apply inr_mem_disjSum.mpr
      simp only [large,↓reduceIte]
      apply mem_biUnion.mpr
      refine ⟨(cfamily L N k).degree c.val.1,mem_range.mpr lt,mem_product.mpr ⟨seed,?_⟩⟩
      have e : n - (cfamily L N k).degree c.val.1 =
          (c.val.2.map (Sh L N k).degree).sum := by omega
      change (fun t : ↥T => c.val.2.count t.val) ∈ multisets d _
      rw [e]
      exact multiplicities T G.degree _ near (fun t _ => (cut_pos k).trans
        (shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) t))
  have inject : Set.InjOn encode S := by
    rintro (i|⟨j,c⟩) hi (i'|⟨j',c'⟩) hi' eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · have pair := Sum.inr.inj eq
      have equal : c.val.2 = c'.val.2 := by
        apply Multiset.ext.mpr
        intro t
        by_cases ht : t ∈ T
        · exact congrFun (congrArg Prod.snd pair) ⟨t,ht⟩
        · have absent := fun (h : t ∈ c.val.2) => ht ((birth_mem hi).2.1 t h)
          have absent' := fun (h : t ∈ c'.val.2) => ht ((birth_mem hi').2.1 t h)
          simp [Multiset.count_eq_zero.mpr absent,Multiset.count_eq_zero.mpr absent']
      have sizes := congrArg Multiset.card equal
      rw [arity j c,arity j' c'] at sizes
      obtain rfl : j = j' := Fin.ext (by omega)
      have seedEq : c.val.1 = c'.val.1 := congrArg (Prod.fst : F.Label × (↥T → ℕ) → F.Label) pair
      have keyEq : c = c' := Subtype.ext (Prod.ext seedEq equal)
      cases keyEq
      rfl
  have bound := (Nat.cast_le (α := ℝ)).mpr (card_le_card_of_injOn encode maps inject)
  dsimp only [target] at bound
  rw [card_disjSum,Nat.cast_add] at bound
  apply bound.trans (add_le_add_right _ _)
  split_ifs with large
  · have hn := (cut_pos k).trans (by omega : cut k ≤ n)
    have sized (m : ℕ) := multiset_count_vertex d m (cut k) n a2 s0
      (c := 7) (by norm_num) (K := polyK k) (polyK_nonneg k) (cut_pos k)
      (fun t => shells_lower (cfamily L N k) (cut k) (cut (k+1)) (clower L N k) t.val)
      (types_count hn z (by linarith : 1 ≤ a) old oldA)
    calc
      _ ≤ ∑ b ∈ range n, (((liveRooted L N k b z) ×ˢ multisets d (n-b)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range n) (t := fun b =>
          (liveRooted L N k b z) ×ˢ multisets d (n-b)))
      _ ≤ _ := sum_le_sum fun b _ => by
        rw [card_product,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (sized (n-b)) (Nat.cast_nonneg _)
  · simp

/-! ## Atoms accumulate without multiplicity -/

/-- The atoms of degree `m` were installed at one rotation: those present
after rotation `k+1` are the old ones if `m < cut k` and the newly installed
ones otherwise. -/
theorem atoms_step (L N k m : ℕ) (z : Fin L) :
    (liveAtoms L N (k+1) m z).card ≤ (liveAtoms L N k m z).card ∨
      (liveAtoms L N (k+1) m z).card ≤ (liveRooted L N k m z).card := by
  by_cases h : m < cut k
  · left
    have sub : liveAtoms L N (k+1) m z ⊆ (liveAtoms L N k m z).image
        (Sum.inl : _ → (atomsNext (cfamily L N k) (cut (k+1))).Label) := by
      rintro (Y | i) hY
      · obtain ⟨deg, an, lv⟩ := mem_liveAtoms.mp hY
        exact mem_image_of_mem _ (mem_liveAtoms.mpr ⟨deg, an, lv⟩)
      · have deg : (cfamily L N k).degree i.val = m := (mem_liveAtoms.mp hY).1
        have := clower L N k i.val
        omega
    exact (card_le_card sub).trans card_image_le
  · right
    let P := univ.filter fun i : ((cfamily L N k).toFamily.select
      (installed (cfamily L N k).toFamily (cut (k+1)))).Label => i.val ∈ liveRooted L N k m z
    have sub : liveAtoms L N (k+1) m z ⊆ P.image
        (Sum.inr : _ → (atomsNext (cfamily L N k) (cut (k+1))).Label) := by
      rintro (Y | i) hY
      · have deg : (cfamily L N k).atoms.degree Y = m := (mem_liveAtoms.mp hY).1
        have := atom_degree_lt L N k Y
        omega
      · obtain ⟨deg, an, lv⟩ := mem_liveAtoms.mp hY
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, mem_liveRooted.mpr ⟨deg, an, lv⟩⟩)
    have inj := card_le_card_of_injOn (s := P) (t := liveRooted L N k m z) (fun i => i.val)
      (fun i hi => (mem_filter.mp hi).2) (fun _ _ _ _ eq => Subtype.ext eq)
    exact ((card_le_card sub).trans card_image_le).trans inj

/-! ## An explicit base, uniform in box, arity and rotation -/

private def slack (k : ℕ) : ℝ := (4/5:ℝ)^k
private def fee (k : ℕ) : ℝ :=
  2*7*polyK k*(Real.exp (-slack k*cut k)/(1-Real.exp (-slack k)))
private def loss (k : ℕ) := 2*slack k + fee k + Real.log 2 / cut k
private def base (k : ℕ) := 2 * Real.exp (∑ j ∈ range k, loss j)

private theorem cut_real (k : ℕ) : (15/8:ℝ)^k ≤ cut k := by
  have h := Nat.le_ceil ((15/8:ℚ)^k)
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at cast
  exact cast

private theorem cut_le_two (k : ℕ) : (cut k : ℝ) ≤ 2^k := by
  have h : cut k ≤ 2^k := by
    induction k with
    | zero => exact first_cuts.1.le
    | succ k ih =>
      have := cut_double k
      rw [pow_succ]
      omega
  exact_mod_cast h

private theorem slack_pos (k : ℕ) : 0 < slack k := by dsimp [slack]; positivity
private theorem slack_le (k : ℕ) : slack k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private theorem slack_sq (k : ℕ) : 1 ≤ slack k ^ 2 * cut k := by
  calc
    _ ≤ ((4/5:ℝ)^2*(15/8))^k := one_le_pow₀ (by norm_num)
    _ = slack k ^ 2 * (15/8:ℝ)^k := by rw [mul_pow,← pow_mul, Nat.mul_comm,pow_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (cut_real _) (sq_nonneg _)

private theorem den_pos (k : ℕ) : 0 < 1-Real.exp (-slack k) :=
  sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr (slack_pos k)))

private theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  have := den_pos k
  have := polyK_nonneg k
  unfold fee
  positivity

private theorem inv_cut (k : ℕ) : 1/(cut k : ℝ) ≤ (8/15:ℝ)^k := by
  rw [one_div, show (8/15:ℝ)^k = ((15/8:ℝ)^k)⁻¹ by rw [← inv_pow]; norm_num]
  exact inv_anti₀ (by positivity) (cut_real k)

theorem polyK_le (k : ℕ) : polyK k ≤ 230496*(64:ℝ)^k := by
  have c1 : (1:ℝ) ≤ cut k := by exact_mod_cast cut_pos k
  have c0 : (0:ℝ) ≤ cut k := by linarith
  have h6 : (cut k : ℝ)^6 ≤ (64:ℝ)^k := by
    calc
      _ ≤ ((2:ℝ)^k)^6 := pow_le_pow_left₀ c0 (cut_le_two k) 6
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  unfold polyK shellPoly
  push_cast
  calc
    2*(cut k : ℝ)*(6*(3*(2*(cut k : ℝ))+1)^2*(2*(cut k : ℝ)*(6*(2*(cut k : ℝ))+2)^2))
        ≤ 2*(cut k : ℝ)*(6*(7*(cut k : ℝ))^2*(2*(cut k : ℝ)*(14*(cut k : ℝ))^2)) := by
      gcongr <;> linarith
    _ = 230496*(cut k : ℝ)^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- The numeral in front of the geometric majorant of `fee`. -/
private def feeC : ℝ := 2*7*230496*39916800*2

private theorem fee_majorant (k : ℕ) : fee k ≤ feeC*(163840/177147:ℝ)^k := by
  let s := slack k
  have hs : 0 < s := slack_pos k
  have s1 : s ≤ 1 := slack_le k
  have denominator := den_pos k
  have den : (1-Real.exp (-s))⁻¹ ≤ 2*(5/4:ℝ)^k := by
    have h2 : (1-Real.exp (-s))⁻¹ ≤ 2/s := by
      rw [inv_le_comm₀ denominator (by positivity)]
      rw [inv_div,Real.exp_neg]
      have inv : (Real.exp s)⁻¹ ≤ (1+s)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp s])
      have half : s/2 ≤ 1-(1+s)⁻¹ := by
        rw [le_sub_comm, inv_le_comm₀ (by positivity) (by linarith)]
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith [mul_nonneg hs.le (sub_nonneg.mpr s1)]
      linarith
    have e : 2/s = 2*(5/4:ℝ)^k := by
      dsimp [s, slack]
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num
    exact h2.trans_eq e
  have arg : (3/2:ℝ)^k ≤ s*(cut k) := by
    calc
      _ = (4/5:ℝ)^k*(15/8:ℝ)^k := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (cut_real _) hs.le
  have v0 : (0:ℝ) < (3/2:ℝ)^k := by positivity
  have expBound : Real.exp (-(s*cut k)) ≤ 39916800*(2048/177147:ℝ)^k := by
    have mono : Real.exp (-(s*cut k)) ≤ Real.exp (-(3/2:ℝ)^k) :=
      Real.exp_le_exp.mpr (neg_le_neg arg)
    have fact := Real.pow_div_factorial_le_exp _ v0.le 11
    have f11 : ((Nat.factorial 11 : ℕ) : ℝ) = 39916800 := by norm_num [Nat.factorial]
    rw [f11] at fact
    have p11 : ((3/2:ℝ)^k)^11 = (177147/2048:ℝ)^k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [p11] at fact
    have w0 : (0:ℝ) < (177147/2048:ℝ)^k := by positivity
    have inv : (2048/177147:ℝ)^k = ((177147/2048:ℝ)^k)⁻¹ := by
      rw [← inv_pow]; norm_num
    refine mono.trans ?_
    rw [Real.exp_neg, inv, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    rw [mul_inv, inv_inv, ← div_eq_inv_mul]
    exact fact
  have poly := polyK_le k
  have p0 := polyK_nonneg k
  have e0 : 0 ≤ Real.exp (-(s*cut k)) := (Real.exp_pos _).le
  have d0 : 0 ≤ (1-Real.exp (-s))⁻¹ := inv_nonneg.mpr denominator.le
  calc
    fee k = 2*7*(polyK k*(Real.exp (-(s*cut k))*(1-Real.exp (-s))⁻¹)) := by
      unfold fee
      rw [neg_mul, div_eq_mul_inv]
      ring
    _ ≤ 2*7*((230496*(64:ℝ)^k)*((39916800*(2048/177147:ℝ)^k)*(2*(5/4:ℝ)^k))) := by
      gcongr
    _ = feeC*((64:ℝ)^k*(2048/177147:ℝ)^k*(5/4:ℝ)^k) := by unfold feeC; ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

private theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by
  have hs := slack_pos k
  have h := fee_nonneg k
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  dsimp [loss]
  positivity

private theorem geom_partial {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (k : ℕ) :
    ∑ j ∈ range k, r^j ≤ 1/(1-r) := by
  rw [range_eq_Ico]
  simpa using geom_sum_Ico_le_of_lt_one r0 r1 (m := 0) (n := k)

/-- The partial sums of the per-rotation exponent stay below a numeral. -/
private theorem loss_total (k : ℕ) : ∑ j ∈ range k, loss j ≤ 35*10^14 := by
  have log2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have log0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have each (j : ℕ) : loss j ≤
      2*(4/5:ℝ)^j + feeC*(163840/177147:ℝ)^j + Real.log 2*(8/15:ℝ)^j := by
    have f := fee_majorant j
    have c := mul_le_mul_of_nonneg_left (inv_cut j) log0
    rw [mul_one_div] at c
    dsimp [loss, slack]
    linarith
  have g₁ := geom_partial (r := 4/5) (by norm_num) (by norm_num) k
  have g₂ := geom_partial (r := 163840/177147) (by norm_num) (by norm_num) k
  have g₃ := geom_partial (r := 8/15) (by norm_num) (by norm_num) k
  have sum3 : ∑ j ∈ range k, Real.log 2*(8/15:ℝ)^j ≤ 0.7*(1/(1-8/15)) := by
    rw [← mul_sum]
    exact mul_le_mul (by linarith) g₃ (sum_nonneg fun _ _ => by positivity) (by norm_num)
  have sum2 : ∑ j ∈ range k, feeC*(163840/177147:ℝ)^j ≤ feeC*(1/(1-163840/177147)) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left g₂ (by unfold feeC; norm_num)
  calc
    _ ≤ ∑ j ∈ range k,
        (2*(4/5:ℝ)^j + feeC*(163840/177147:ℝ)^j + Real.log 2*(8/15:ℝ)^j) :=
      sum_le_sum fun j _ => each j
    _ = 2*∑ j ∈ range k, (4/5:ℝ)^j + ∑ j ∈ range k, feeC*(163840/177147:ℝ)^j +
        ∑ j ∈ range k, Real.log 2*(8/15:ℝ)^j := by
      rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ ≤ 2*(1/(1-4/5)) + feeC*(1/(1-163840/177147)) + 0.7*(1/(1-8/15)) := by gcongr
    _ ≤ 35*10^14 := by unfold feeC; norm_num

private theorem base_mono (k : ℕ) : base k ≤ base (k+1) := by
  unfold base
  rw [sum_range_succ]
  gcongr
  linarith [loss_nonneg k]

private theorem live_rate (L N k : ℕ) :
    (∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ (base k)^m) ∧
    (∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ (base k)^m) := by
  induction k with
  | zero =>
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have sub : liveRooted L N 0 m z ⊆ {z} :=
        fun _ hi => mem_singleton.mpr (mem_liveRooted.mp hi).2.1
      have one : (liveRooted L N 0 m z).card ≤ 1 :=
        (card_le_card sub).trans_eq (card_singleton z)
      exact (Nat.cast_le_one.mpr one).trans (one_le_pow₀ (by norm_num [base]))
    · have empty : liveAtoms L N 0 m z = ∅ :=
        eq_empty_of_forall_notMem fun Y => Empty.elim (Y : Empty)
      rw [empty, card_empty, Nat.cast_zero]
      exact pow_nonneg (by norm_num [base]) m
  | succ k ih =>
    obtain ⟨ihL, ihA⟩ := ih
    have rate : 2 ≤ base k := by
      have := Real.one_le_exp (sum_nonneg (fun j (_ : j ∈ range k) => loss_nonneg j))
      dsimp [base]; linarith
    have b0 : 0 ≤ base k := by linarith
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have h := class_count_step (fun m => ((liveRooted L N k m z).card : ℝ))
        (fun m => ((liveRooted L N (k+1) m z).card : ℝ)) (K := 1) (by norm_num)
        (a := base k) (by linarith) (slack_pos k).le (fee_nonneg k) (cut_pos k)
        (fun n => by simpa using ihL n z)
        (fun n => grow_of_sq (slack_pos k).le (cut_pos k) (slack_sq k))
        (live_step L N k rate (slack_pos k) ihL ihA z) m
      simpa [base, sum_range_succ, Real.exp_add, loss, mul_assoc] using h
    · have up : (base k)^m ≤ (base (k+1))^m := pow_le_pow_left₀ b0 (base_mono k) m
      rcases atoms_step L N k m z with h | h
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihA m z).trans up)
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihL m z).trans up)

/-- The explicit count base. -/
def liveBase : ℝ := 2*Real.exp (35*10^14)

theorem one_le_liveBase : 1 ≤ liveBase := by
  have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 35*10^14)
  unfold liveBase; linarith

private theorem base_le (k : ℕ) : base k ≤ liveBase := by
  unfold base liveBase
  gcongr
  exact loss_total k

/-- **Live labels.** At every rotation `k`, in every box `L` and for every
arity cutoff `N`, at most `liveBase^d` live labels of degree `d` have a given
anchor. -/
theorem live_card_le (L N k d : ℕ) (z : Fin L) :
    ((liveRooted L N k d z).card : ℝ) ≤ liveBase^d :=
  ((live_rate L N k).1 d z).trans
    (pow_le_pow_left₀ (by unfold base; positivity) (base_le k) d)

/-- **Live atoms.** The atoms accumulated over all earlier rotations: at most
`liveBase^d` live atoms of degree `d` have a given anchor. -/
theorem liveAtom_card_le (L N k d : ℕ) (z : Fin L) :
    ((liveAtoms L N k d z).card : ℝ) ≤ liveBase^d :=
  ((live_rate L N k).2 d z).trans
    (pow_le_pow_left₀ (by unfold base; positivity) (base_le k) d)

/-- The semantic form, for one sample: labels of degree `d` anchored at `z`
whose row is not identically zero. -/
theorem nonzero_card_le (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k d : ℕ) (z : Fin L) :
    (((univ.filter fun i : (cfamily L N k).Label => (cfamily L N k).degree i = d ∧
      anchor L N k i = z ∧ ∃ t, (csnapshot γ ω o L N k).rows i t ≠ 0).card : ℕ) : ℝ) ≤
      liveBase^d := by
  refine le_trans ?_ (live_card_le L N k d z)
  exact_mod_cast card_le_card fun i hi => by
    obtain ⟨deg, an, t, ne⟩ := (mem_filter.mp hi).2
    exact mem_liveRooted.mpr ⟨deg, an, live_of_nonzero γ ω o L N k i t ne⟩

/-! ## Labels through a site -/

/-- Live labels of degree `d` whose declared interval contains the site `x`. -/
def liveReading (L N k d x : ℕ) : Finset (cfamily L N k).Label :=
  univ.filter fun i => (cfamily L N k).degree i = d ∧ Live L N k i ∧
    (cfamily L N k).left i ≤ x ∧ x ≤ (cfamily L N k).right i

/-- Live atoms of degree `d` whose declared interval contains the site `x`. -/
def liveAtomReading (L N k d x : ℕ) : Finset (cfamily L N k).atoms.Label :=
  univ.filter fun Y => (cfamily L N k).atoms.degree Y = d ∧ LiveAtom L N k Y ∧
    (cfamily L N k).atomLeft Y ≤ x ∧ x ≤ (cfamily L N k).atomRight Y

private theorem width (d : ℕ) : (2*((3*d : ℕ) : ℝ)+1) ≤ (7:ℝ)^d := by
  have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 6) d
  norm_num at this
  push_cast
  linarith

private theorem reading_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (R : Fin L → Finset ι)
    (x d : ℕ) (sub : S ⊆ (nearSites L x (3*d)).biUnion R)
    (h : ∀ z, ((R z).card : ℝ) ≤ liveBase^d) : (S.card : ℝ) ≤ (7*liveBase)^d := by
  have p0 : 0 ≤ liveBase^d := pow_nonneg (zero_le_one.trans one_le_liveBase) d
  calc
    (S.card : ℝ) ≤ (((nearSites L x (3*d)).biUnion R).card : ℕ) := by
      exact_mod_cast card_le_card sub
    _ ≤ (2*((3*d : ℕ) : ℝ)+1)*liveBase^d := near_count x (3*d) R p0 h
    _ ≤ (7:ℝ)^d*liveBase^d := mul_le_mul_of_nonneg_right (width d) p0
    _ = _ := (mul_pow ..).symm

/-- Live labels of degree `d` whose declared interval contains a given site:
at most `(7·liveBase)^d`. -/
theorem live_reading_card_le (L N k d x : ℕ) :
    ((liveReading L N k d x).card : ℝ) ≤ (7*liveBase)^d := by
  refine reading_bound _ (liveRooted L N k d) x d (fun i hi => ?_) (live_card_le L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hi).2
  have an := anchor_mem k i
  have sp := live_span L N k i lv
  exact mem_biUnion.mpr ⟨anchor L N k i, mem_nearSites.mpr (by omega),
    mem_liveRooted.mpr ⟨deg, rfl, lv⟩⟩

/-- Live atoms of degree `d` whose declared interval contains a given site:
at most `(7·liveBase)^d`. -/
theorem liveAtom_reading_card_le (L N k d x : ℕ) :
    ((liveAtomReading L N k d x).card : ℝ) ≤ (7*liveBase)^d := by
  refine reading_bound _ (liveAtoms L N k d) x d (fun Y hY => ?_) (liveAtom_card_le L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hY).2
  have an := atomAnchor_mem k Y
  have sp := liveAtom_span L N k Y lv
  exact mem_biUnion.mpr ⟨atomAnchor L N k Y, mem_nearSites.mpr (by omega),
    mem_liveAtoms.mpr ⟨deg, rfl, lv⟩⟩

/-! ## Shells of one principal -/

/-- **Live shells of one principal.** Any label `i` of rotation `k` has at
most `shellPoly (m+1)·liveBase^m` live shell indices of connector degree
`m`; the bound does not depend on `i` or its degree. -/
theorem live_shell_card_le (L N k : ℕ) (i : (cfamily L N k).Label) (m : ℕ) :
    ((liveShellIdx L N k i m).card : ℝ) ≤ shellPoly (m+1) * liveBase^m := by
  have o := anchor_mem k i
  exact idx_card one_le_liveBase (fun m z => liveAtom_card_le L N k m z) (o.1.trans o.2)
    (Nat.lt_succ_self m) _ (fun σ hσ => (mem_filter.mp hσ).2)

/-! ## Non-vacuity -/

/-- The bare flip at `z` is live and is the one counted label at rotation `0`. -/
theorem bare_live (L N : ℕ) (z : Fin L) : liveRooted L N 0 1 z = {z} := by
  ext i
  constructor
  · intro h
    exact mem_singleton.mpr (mem_liveRooted.mp h).2.1
  · intro h
    rw [mem_singleton.mp h]
    exact mem_liveRooted.mpr ⟨rfl, rfl, trivial⟩

/-- `Live` is not empty on new keys: at rotation `1` the key "seed `i`, one
base shell of the principal `i`" is live, has degree `2`, anchor `i` and
flip zero. -/
theorem live_key_exists (L N : ℕ) (hN : 0 < N) (i : Fin L) :
    ∃ x : (cfamily L N 1).Label, (cfamily L N 1).degree x = 2 ∧ anchor L N 1 x = i ∧
      Live L N 1 x ∧ (cfamily L N 1).flip x = 0 ∧ ∃ j c, x = Sum.inr ⟨j, c⟩ := by
  have acc : accepted (cfamily L N 0).toFamily (cut 1) (i : (cfamily L N 0).Label) := by
    refine ⟨?_, ?_⟩
    · change 1 < cut 1
      rw [first_cuts.2.1]
      norm_num
    · change (Pi.single i 1 : Config L) ≠ 0
      intro h
      have := congrFun h i
      simp at this
  let pr : Principal (cfamily L N 0) (cut 1) := ⟨i, acc⟩
  let q : (Sh L N 0).Label := ⟨pr, .inl ()⟩
  let w : Word (Sh L N 0).Label (cfamily L N 0).Label 1 := (q, i)
  let c : Birth L N 0 ⟨0, hN⟩ := ⟨key 1 w, mem_image_of_mem _ (mem_univ w)⟩
  have only : ∀ q' ∈ c.val.2, q' = q := fun q' hq' =>
    List.mem_singleton.mp (Multiset.mem_coe.mp hq')
  have fl : (Pi.single i 1 : Config L) + ((Pi.single i 1 : Config L) + 0) = 0 := by
    funext y
    by_cases h : y = i
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply]
      decide
    · simp [h]
  refine ⟨Sum.inr ⟨⟨0, hN⟩, c⟩, rfl, rfl, ⟨trivial, ?_, ?_⟩, fl, _, _, rfl⟩
  · intro q' hq'
    rw [only q' hq']
    exact ⟨trivial, trivial⟩
  · have hr : keyRight (cfamily L N 0) (Sh L N 0) (shellRight (cfamily L N 0) (cut 1)) 1 c ≤
        min (i.val + 1) (L - 1) := by
      apply max'_le
      intro v hv
      rcases mem_insert.mp hv with h | h
      · rw [h]
        exact le_rfl
      · obtain ⟨q', hq', rfl⟩ := mem_image.mp h
        rw [only q' (Multiset.mem_toFinset.mp hq')]
        exact le_rfl
    have hl : i.val - 1 ≤
        keyLeft (cfamily L N 0) (Sh L N 0) (shellLeft (cfamily L N 0) (cut 1)) 1 c := by
      apply le_min'
      intro v hv
      rcases mem_insert.mp hv with h | h
      · rw [h]
        exact le_rfl
      · obtain ⟨q', hq', rfl⟩ := mem_image.mp h
        rw [only q' (Multiset.mem_toFinset.mp hq')]
        exact le_rfl
    change keyRight (cfamily L N 0) (Sh L N 0) (shellRight (cfamily L N 0) (cut 1)) 1 c + 1 ≤
      keyLeft (cfamily L N 0) (Sh L N 0) (shellLeft (cfamily L N 0) (cut 1)) 1 c + 3 * 2
    omega

/-- `LiveAtom` is not empty: the key of `live_key_exists` is installed at
rotation `2` and is a live atom of degree `2` anchored at `i`. -/
theorem live_atom_exists (L N : ℕ) (hN : 0 < N) (i : Fin L) :
    ∃ Y : (cfamily L N 2).atoms.Label, (cfamily L N 2).atoms.degree Y = 2 ∧
      atomAnchor L N 2 Y = i ∧ LiveAtom L N 2 Y := by
  obtain ⟨x, deg, an, lv, fl, _⟩ := live_key_exists L N hN i
  have inst : installed (cfamily L N 1).toFamily (cut 2) x := by
    refine ⟨?_, fl⟩
    rw [deg, first_cuts.2.2.1]
    norm_num
  exact ⟨Sum.inr ⟨x, inst⟩, deg, an, lv⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Count
