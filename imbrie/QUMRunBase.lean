import imbrie.QUGaugeMeas
import imbrie.QUGaugeBorel

/-!
# QUMRunBase · skeleton isomorphisms of states, and the measurability toolkit (worker MRUN)

Round "upstream" (2026-12-07), worker MRUN. Log: `QU_MRUN_log.md`.

The states of the completed formal run have index types (`aIdx`, `ord.idx`, `pend.idx`) that vary
with the sample (the weak pass reads `R_g ≠ 0`; see `QUMRunChart`). Two states are compared through
a **skeleton isomorphism** `GIso Y Y'`: equivalences of the three index types along which every
discrete datum that the run READS agrees (grades, weights, bookings, bases, the kinds of the atoms
with the table budget erased, the liveness and the interval of the origin of every pending
record), and the clock, the partition and the plus label agree. The operators are not compared: they
are the numeric part, whose measurability is carried by the charts of `QUMRunChart`.

What is deliberately NOT compared (never read by the run, so it may differ): the frame `U`, the
registers `Npos`, `Nres`, the budgets `ρ` of the tables, the flags `isPart`, the anchors, the
bookings of pending records, the grade and the `nz` flag of an origin, the waiting objects and the
cores of the register view.

Contents: `KindS`, `kindS` (an atom kind without the table budget) and the readers of kinds;
`finE`, `mapB` (bookings carried along an equality of partitions); `GIso` with `refl`, `symm`,
`trans`; the entrywise-measurability toolkit (`EMeas` of commutators, finite sums, list folds,
`tsum` over a countable index, `emeas_tsum`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUMRun

open MBL ImbrieModel PX PX.PW QUGaugeBorel

variable {L : ℕ}

/-! ## Atom kinds without the table budget -/

/-- An atom kind with the budget `ρ` of a table erased. -/
inductive KindS (L : ℕ) where
  | bare
  | pos (p : ℕ) (α : ℝ)
  | table (core : Finset (Fin L))

/-- Erase the budget of a table, the source of a bare atom, and the anchor and the interval of a
positive atom (none of them is read by the run). -/
def kindS : AtomKind L → KindS L
  | .bare _ => .bare
  | .pos p _ α _ => .pos p α
  | .table K _ => .table K

/-- The grade read from an erased kind. -/
def gradeS : KindS L → ℕ
  | .pos p _ => p
  | _ => 0

/-- The weight read from an erased kind. -/
def weightS : KindS L → ℝ
  | .pos _ α => α
  | _ => 1

/-- The core of a table, `none` for another kind. -/
def coreS : KindS L → Option (Finset (Fin L))
  | .table K => some K
  | _ => none

theorem isPos_iff {n : ℕ} (d : Atom L n) :
    d.IsPos ↔ ∃ p α, kindS d.kind = KindS.pos p α := by
  unfold Atom.IsPos
  cases d.kind <;> simp [kindS]

theorem isPos_congr {n n' : ℕ} {d : Atom L n} {d' : Atom L n'} (h : kindS d'.kind = kindS d.kind) :
    d'.IsPos ↔ d.IsPos := by
  rw [isPos_iff, isPos_iff, h]

theorem grade_eq {n : ℕ} (d : Atom L n) : d.grade = gradeS (kindS d.kind) := by
  unfold Atom.grade
  cases d.kind <;> rfl

theorem weight_eq {n : ℕ} (d : Atom L n) : d.weight = weightS (kindS d.kind) := by
  unfold Atom.weight
  cases d.kind <;> rfl

theorem grade_congr {n n' : ℕ} {d : Atom L n} {d' : Atom L n'} (h : kindS d'.kind = kindS d.kind) :
    d'.grade = d.grade := by
  rw [grade_eq, grade_eq, h]

theorem weight_congr {n n' : ℕ} {d : Atom L n} {d' : Atom L n'}
    (h : kindS d'.kind = kindS d.kind) : d'.weight = d.weight := by
  rw [weight_eq, weight_eq, h]

theorem isTable_iff {n : ℕ} (d : Atom L n) (K : Finset (Fin L)) :
    (∃ ρ, d.kind = .table K ρ) ↔ kindS d.kind = KindS.table K := by
  cases d.kind <;> simp [kindS]

/-! ## Bookings along an equality of partitions -/

/-- The cells of `P` as cells of `P'`, along `P' = P`. -/
def finE {P P' : Partition L} (h : P' = P) : Fin P.n ≃ Fin P'.n :=
  finCongr (congrArg Partition.n h).symm

/-- A booking of `P` as a booking of `P'`, along `P' = P`. -/
def mapB {P P' : Partition L} (h : P' = P) (B : Finset (Fin P.n)) : Finset (Fin P'.n) :=
  B.map (finE h).toEmbedding

section MapB
variable {P P' : Partition L}

@[simp] theorem finE_rfl (c : Fin P.n) : finE (rfl : P = P) c = c := by
  simp [finE]

@[simp] theorem mapB_rfl (B : Finset (Fin P.n)) : mapB (rfl : P = P) B = B := by
  simp [mapB, finE]

theorem finE_val (h : P' = P) (c : Fin P.n) : (finE h c).val = c.val := by
  subst h; simp

theorem mem_mapB (h : P' = P) {B : Finset (Fin P.n)} {c : Fin P.n} :
    finE h c ∈ mapB h B ↔ c ∈ B := by
  subst h; simp

theorem cell_finE (h : P' = P) (c : Fin P.n) : P'.cell (finE h c) = P.cell c := by
  subst h; simp

theorem phys_mapB (h : P' = P) (B : Finset (Fin P.n)) : P'.phys (mapB h B) = P.phys B := by
  subst h; simp

theorem card_mapB (h : P' = P) (B : Finset (Fin P.n)) : (mapB h B).card = B.card := by
  subst h; simp

theorem mapB_union (h : P' = P) (B B' : Finset (Fin P.n)) :
    mapB h (B ∪ B') = mapB h B ∪ mapB h B' := by
  subst h; simp

theorem mapB_inter (h : P' = P) (B B' : Finset (Fin P.n)) :
    mapB h (B ∩ B') = mapB h B ∩ mapB h B' := by
  subst h; simp

theorem mapB_empty (h : P' = P) : mapB h (∅ : Finset (Fin P.n)) = ∅ := by
  subst h; simp

theorem mapB_singleton (h : P' = P) (c : Fin P.n) : mapB h {c} = {finE h c} := by
  subst h; simp

theorem nonempty_mapB (h : P' = P) {B : Finset (Fin P.n)} : (mapB h B).Nonempty ↔ B.Nonempty := by
  subst h; simp

theorem mapB_inj (h : P' = P) {B B' : Finset (Fin P.n)} : mapB h B = mapB h B' ↔ B = B' := by
  subst h; simp

theorem lo_mapB (h : P' = P) (B : Finset (Fin P.n)) : lo (mapB h B) = lo B := by
  subst h; simp

theorem hi_mapB (h : P' = P) (B : Finset (Fin P.n)) : hi (mapB h B) = hi B := by
  subst h; simp

theorem rebook_mapB (h : P' = P) (Q : Partition L) (B : Finset (Fin P.n)) :
    P'.rebook Q (mapB h B) = P.rebook Q B := by
  subst h; simp

theorem mapB_mapB {P'' : Partition L} (h : P' = P) (h' : P'' = P') (B : Finset (Fin P.n)) :
    mapB h' (mapB h B) = mapB (h'.trans h) B := by
  subst h; subst h'; simp

theorem mapB_symm (h : P' = P) (B : Finset (Fin P.n)) : mapB h.symm (mapB h B) = B := by
  subst h; simp

theorem mapB_biUnion {α : Type*} (h : P' = P) (s : Finset α) (f : α → Finset (Fin P.n)) :
    mapB h (s.biUnion f) = s.biUnion fun a => mapB h (f a) := by
  subst h; simp

theorem mapB_foldr_union {α : Type*} (h : P' = P) (l : List α) (f : α → Finset (Fin P.n)) :
    mapB h ((l.map f).foldr (· ∪ ·) ∅) = (l.map fun a => mapB h (f a)).foldr (· ∪ ·) ∅ := by
  subst h; simp

end MapB

/-! ## Skeleton isomorphisms -/

/-- **A skeleton isomorphism** `Y ≅ Y'` of two states with their register views: equivalences of the
atom, ordinary and pending index types along which every discrete datum read by the run agrees. -/
structure GIso (Y Y' : GState L) where
  ea : Y.st.aIdx ≃ Y'.st.aIdx
  eo : Y.st.ord.idx ≃ Y'.st.ord.idx
  ep : Y.st.pend.idx ≃ Y'.st.pend.idx
  hk : Y'.st.k = Y.st.k
  hpart : Y'.st.part = Y.st.part
  hplus : Y'.st.plus = Y.st.plus
  akind : ∀ j, kindS (Y'.st.atom (ea j)).kind = kindS (Y.st.atom j).kind
  abook : ∀ j, (Y'.st.atom (ea j)).book = mapB hpart (Y.st.atom j).book
  ograde : ∀ i, (Y'.st.ord.entry (eo i)).grade = (Y.st.ord.entry i).grade
  oweight : ∀ i, (Y'.st.ord.entry (eo i)).weight = (Y.st.ord.entry i).weight
  obook : ∀ i, (Y'.st.ord.entry (eo i)).book = mapB hpart (Y.st.ord.entry i).book
  pgrade : ∀ q, (Y'.st.pend.entry (ep q)).grade = (Y.st.pend.entry q).grade
  pweight : ∀ q, (Y'.st.pend.entry (ep q)).weight = (Y.st.pend.entry q).weight
  pbase : ∀ q, (Y'.st.pend.entry (ep q)).base = mapB hpart (Y.st.pend.entry q).base
  plive : ∀ q, Y'.geo.live (Y'.orig (ep q)) = Y.geo.live (Y.orig q)
  pI : ∀ q, (Y'.geo.origin (Y'.orig (ep q))).I = (Y.geo.origin (Y.orig q)).I

namespace GIso

/-- The identity. -/
def refl (Y : GState L) : GIso Y Y where
  ea := Equiv.refl _
  eo := Equiv.refl _
  ep := Equiv.refl _
  hk := rfl
  hpart := rfl
  hplus := rfl
  akind := fun _ => rfl
  abook := fun _ => (mapB_rfl _).symm
  ograde := fun _ => rfl
  oweight := fun _ => rfl
  obook := fun _ => (mapB_rfl _).symm
  pgrade := fun _ => rfl
  pweight := fun _ => rfl
  pbase := fun _ => (mapB_rfl _).symm
  plive := fun _ => rfl
  pI := fun _ => rfl

/-- The inverse. -/
def symm {Y Y' : GState L} (σ : GIso Y Y') : GIso Y' Y where
  ea := σ.ea.symm
  eo := σ.eo.symm
  ep := σ.ep.symm
  hk := σ.hk.symm
  hpart := σ.hpart.symm
  hplus := σ.hplus.symm
  akind := fun j => by
    have := σ.akind (σ.ea.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  abook := fun j => by
    have := σ.abook (σ.ea.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [this, mapB_symm]
  ograde := fun i => by
    have := σ.ograde (σ.eo.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  oweight := fun i => by
    have := σ.oweight (σ.eo.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  obook := fun i => by
    have := σ.obook (σ.eo.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this, mapB_symm]
  pgrade := fun q => by
    have := σ.pgrade (σ.ep.symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  pweight := fun q => by
    have := σ.pweight (σ.ep.symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  pbase := fun q => by
    have := σ.pbase (σ.ep.symm q)
    rw [Equiv.apply_symm_apply] at this
    rw [this, mapB_symm]
  plive := fun q => by
    have := σ.plive (σ.ep.symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  pI := fun q => by
    have := σ.pI (σ.ep.symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

/-- The composite. -/
def trans {Y Y' Y'' : GState L} (σ : GIso Y Y') (τ : GIso Y' Y'') : GIso Y Y'' where
  ea := σ.ea.trans τ.ea
  eo := σ.eo.trans τ.eo
  ep := σ.ep.trans τ.ep
  hk := τ.hk.trans σ.hk
  hpart := τ.hpart.trans σ.hpart
  hplus := τ.hplus.trans σ.hplus
  akind := fun j => (τ.akind (σ.ea j)).trans (σ.akind j)
  abook := fun j => by
    show (Y''.st.atom (τ.ea (σ.ea j))).book = _
    rw [τ.abook, σ.abook, mapB_mapB]
  ograde := fun i => (τ.ograde (σ.eo i)).trans (σ.ograde i)
  oweight := fun i => (τ.oweight (σ.eo i)).trans (σ.oweight i)
  obook := fun i => by
    show (Y''.st.ord.entry (τ.eo (σ.eo i))).book = _
    rw [τ.obook, σ.obook, mapB_mapB]
  pgrade := fun q => (τ.pgrade (σ.ep q)).trans (σ.pgrade q)
  pweight := fun q => (τ.pweight (σ.ep q)).trans (σ.pweight q)
  pbase := fun q => by
    show (Y''.st.pend.entry (τ.ep (σ.ep q))).base = _
    rw [τ.pbase, σ.pbase, mapB_mapB]
  plive := fun q => (τ.plive (σ.ep q)).trans (σ.plive q)
  pI := fun q => (τ.pI (σ.ep q)).trans (σ.pI q)

/-- The cells of `Y` as cells of `Y'`. -/
def ec {Y Y' : GState L} (σ : GIso Y Y') : Fin Y.st.part.n ≃ Fin Y'.st.part.n := finE σ.hpart

theorem trans_ec {Y Y' Y'' : GState L} (σ : GIso Y Y') (τ : GIso Y' Y'') (c : Fin Y.st.part.n) :
    (σ.trans τ).ec c = τ.ec (σ.ec c) := by
  apply Fin.ext
  simp only [ec, finE_val]

theorem symm_ec {Y Y' : GState L} (σ : GIso Y Y') (c : Fin Y'.st.part.n) :
    σ.symm.ec c = σ.ec.symm c := by
  apply Fin.ext
  have h1 := finE_val σ.hpart (σ.ec.symm c)
  rw [show finE σ.hpart (σ.ec.symm c) = c from σ.ec.apply_symm_apply c] at h1
  simp only [ec, finE_val]
  exact h1

end GIso

/-! ## Entrywise measurability -/

section EMeasKit
variable {Ω : Type*} [MeasurableSpace Ω]

theorem emeas_comm {ι : Type*} [Fintype ι] {K K' : Ω → Matrix ι ι ℂ} (h : EMeas K)
    (h' : EMeas K') : EMeas (fun x => K x * K' x - K' x * K x) :=
  (h.mul h').sub (h'.mul h)

theorem emeas_pcomm {K K' : Ω → Op L} (h : EMeas K) (h' : EMeas K') :
    EMeas (fun x => PX.comm (K x) (K' x)) :=
  emeas_comm h h'

theorem emeas_rsmul {ι κ : Type*} {c : Ω → ℝ} (hc : Measurable c) {K : Ω → Matrix ι κ ℂ}
    (h : EMeas K) : EMeas (fun x => ((c x : ℝ) : ℂ) • K x) :=
  EMeas.smul (Complex.measurable_ofReal.comp hc) h

theorem emeas_finsetSum {ι κ α : Type*} (s : Finset α) {K : α → Ω → Matrix ι κ ℂ}
    (h : ∀ a ∈ s, EMeas (K a)) : EMeas (fun x => ∑ a ∈ s, K a x) := fun i j => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun a ha => h a ha i j

theorem emeas_of_eq {ι κ : Type*} {K K' : Ω → Matrix ι κ ℂ} (h : EMeas K) (e : ∀ x, K x = K' x) :
    EMeas K' := by
  have : K = K' := funext e
  rw [← this]; exact h

/-- A fold of commutators keeps entrywise measurability. -/
theorem emeas_foldl_comm {β : Type*} (l : List β) (A : β → Ω → Op L) (hA : ∀ b ∈ l, EMeas (A b))
    {F₀ : Ω → Op L} (h₀ : EMeas F₀) :
    EMeas (fun x => l.foldl (fun Y b => PX.comm (A b x) Y) (F₀ x)) := by
  induction l generalizing F₀ with
  | nil => simpa using h₀
  | cons b l ih =>
    simp only [List.foldl_cons]
    exact ih (fun c hc => hA c (List.mem_cons_of_mem _ hc))
      (emeas_pcomm (hA b (by simp)) h₀)

/-- **Countable sums of measurable complex functions are measurable** (Mathlib's
`Measurable.tsum`). -/
theorem measurable_tsum_complex {ι : Type*} [Countable ι] {f : ι → Ω → ℂ}
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => ∑' i, f i x :=
  Measurable.tsum hf

/-- The summability of a complex series is the finiteness of the `ℝ≥0∞` series of the norms. -/
theorem summable_iff_ennreal {ι : Type*} (g : ι → ℂ) :
    Summable g ↔ ∑' i, ((‖g i‖₊ : NNReal) : ENNReal) ≠ ⊤ := by
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [coe_nnnorm]
  exact (summable_norm_iff (E := ℂ)).symm

/-- **Countable sums of entrywise measurable matrices are entrywise measurable.** -/
theorem emeas_tsum {ι κ α : Type*} [Countable ι] [Countable κ] [Countable α]
    {K : α → Ω → Matrix ι κ ℂ} (h : ∀ a, EMeas (K a)) : EMeas (fun x => ∑' a, K a x) := by
  intro u v
  set S : Set Ω := {x | ∀ u' v', Summable fun a => K a x u' v'}
  have hS : MeasurableSet S := by
    have e1 : S = ⋂ u', ⋂ v', {x | Summable fun a => K a x u' v'} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e1]
    refine MeasurableSet.iInter fun u' => MeasurableSet.iInter fun v' => ?_
    have e2 : {x | Summable fun a => K a x u' v'} =
        (fun x => ∑' a, ((‖K a x u' v'‖₊ : NNReal) : ENNReal)) ⁻¹' {⊤}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      rw [← ne_eq]
      exact summable_iff_ennreal _
    rw [e2]
    exact (Measurable.tsum fun a =>
      measurable_coe_nnreal_ennreal.comp (h a u' v').nnnorm) (measurableSet_singleton _).compl
  have e3 : (fun x => (∑' a, K a x) u v) =
      fun x => if x ∈ S then ∑' a, K a x u v else 0 := by
    funext x
    have hdef : (∑' a, K a x) u v = (∑' a, (fun u' v' => K a x u' v' : ι → κ → ℂ)) u v := rfl
    rw [hdef]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      have h1 : Summable (fun a => (fun u' v' => K a x u' v' : ι → κ → ℂ)) :=
        Pi.summable.2 fun u' => Pi.summable.2 fun v' => hx u' v'
      have h2 : Summable (fun a => (fun v' => K a x u v' : κ → ℂ)) :=
        Pi.summable.2 fun v' => hx u v'
      rw [Pi.tsum_apply h1, Pi.tsum_apply h2]
    · simp only [hx, ↓reduceIte]
      have h1 : ¬ Summable (fun a => (fun u' v' => K a x u' v' : ι → κ → ℂ)) := fun hs =>
        hx fun u' v' => Pi.summable.1 (Pi.summable.1 hs u') v'
      rw [tsum_eq_zero_of_not_summable h1]
      rfl
  rw [e3]
  exact Measurable.ite hS (measurable_tsum_complex fun a => h a u v) measurable_const

/-- A sum over a type equivalent to another, read through the equivalence. -/
theorem tsum_equiv {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M] (e : α ≃ β)
    (f : β → M) : ∑' b, f b = ∑' a, f (e a) :=
  (e.tsum_eq f).symm

end EMeasKit

/-! ## Samples -/

/-- **A measurable family of samples**: every coordinate is measurable. -/
def DMeas {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Disorder) : Prop :=
  ∀ y, Measurable (fun x => field (ω x) y) ∧ Measurable (fun x => transverse (ω x) y) ∧
    Measurable (fun x => bond (ω x) y)

theorem dmeas_ofBox (e : CD.Key) : DMeas (fun x : QPT1Price.coords e → ℝ => QPRLT1.ofBox e x) :=
  fun y => ⟨QUGaugeMeas.measurable_field_ofBox e y, QUGaugeMeas.measurable_transverse_ofBox e y,
    QUGaugeMeas.measurable_bond_ofBox e y⟩

theorem DMeas.comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ω : Ω → Disorder}
    (h : DMeas ω) {f : Ω' → Ω} (hf : Measurable f) : DMeas (fun x => ω (f x)) :=
  fun y => ⟨(h y).1.comp hf, (h y).2.1.comp hf, (h y).2.2.comp hf⟩

end QUMRun
