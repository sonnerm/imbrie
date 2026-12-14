import imbrie.GraphPivotReservation

/-! # Private-pivot pruning for order-cutoff BCH trees

In a binary bracket tree `bracket base gen` (representing `[A(gen), base]`), each
internal generator edge `gen` and the root generator carry one energy denominator.
Stopping a generator subtree replaces it by its deterministic acceptance bound,
spending its order in powers of `ε⁻¹` and releasing its usable leaves to ancestors.

1. `exists_private_pruning` (A Thm 37.1, Fable §§15.3, 49.2): if every bracket node
   satisfies `gen.order ≤ R * base.order` and at least one leaf is usable (`B < n`),
   there is a laminar family of retained step-intervals (including the root) with
   exact order conservation `stopped + intervals.card = t.order`, a private usable
   leaf per retained interval, and `stopped ≤ (1 + R) * B`.
2. `short_base_forces_stop`: when an unusable degree-one base meets a generator of
   order `N`, every root-retained private pruning must stop that generator (`stopped ≥ N`),
   confirming the failure mode noted in Fable §49.2.
3. `short_class_pruning`: combining `repeated_flips_le` and `card_overloadedPivots_le`
   at `K = 32` for short block-free classes (`7 * n ≤ 8 * |visited|`) and `R = 15 / 8`
   gives `stopped ≤ (1495 / 2048) * n` and `4 * intervals.card ≥ n` (`θ = 1495 / 2048 < 3 / 4`).
-/

noncomputable section
open scoped BigOperators

namespace ImbrieModel.GraphPrivatePruning

/-- Binary bracket tree of an interaction term; leaf order is additive. -/
inductive BCHTree (α : Type*) : Type _
  | leaf (site : α) : BCHTree α
  | bracket (base gen : BCHTree α) : BCHTree α

namespace BCHTree

/-- Ordered list of bare flip leaves from left to right. -/
def leaves {α : Type*} : BCHTree α → List α
  | leaf x => [x]
  | bracket base gen => base.leaves ++ gen.leaves

/-- Number of bare leaves (order `n ≥ 1`). -/
def order {α : Type*} (t : BCHTree α) : ℕ := t.leaves.length

theorem order_leaf {α : Type*} (x : α) : (leaf x).order = 1 := rfl

theorem order_bracket {α : Type*} (base gen : BCHTree α) :
    (bracket base gen).order = base.order + gen.order := by
  simp [order, leaves]

theorem order_pos {α : Type*} : ∀ t : BCHTree α, 1 ≤ t.order
  | leaf _ => le_rfl
  | bracket base gen => by
      rw [order_bracket]
      have := order_pos base
      omega

/-- Scale-ratio bound `n(gen) ≤ R * n(base)` at every bracket node. -/
def BoundedRatio {α : Type*} (R : ℝ) : BCHTree α → Prop
  | leaf _ => True
  | bracket base gen =>
      (gen.order : ℝ) ≤ R * (base.order : ℝ) ∧ BoundedRatio R base ∧ BoundedRatio R gen

/-- Under the `[L_{k-1}, L_k)` order-cutoff convention with `L_k = (15/8) L_{k-1}`,
every seed/base has order `≥ L_{k-1}` and every generator child has order `≤ (15/8) L_{k-1}`. -/
theorem ratio_of_scaleBand {b g : ℕ} {Lprev : ℝ}
    (hbase : Lprev ≤ (b : ℝ)) (hgen : (g : ℝ) ≤ (15 / 8 : ℝ) * Lprev) :
    (g : ℝ) ≤ (15 / 8 : ℝ) * (b : ℝ) :=
  hgen.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))

/-- Number of unusable leaf positions in `[lo, lo + t.order)`. -/
def unusableCount {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α) : ℕ :=
  ((Finset.Ico lo (lo + t.order)).filter fun i => !usable i).card

theorem unusableCount_le_order {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α) :
    t.unusableCount usable lo ≤ t.order := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp

theorem unusableCount_bracket {α : Type*} (usable : ℕ → Bool) (lo : ℕ)
    (base gen : BCHTree α) :
    (bracket base gen).unusableCount usable lo =
      base.unusableCount usable lo + gen.unusableCount usable (lo + base.order) := by
  unfold unusableCount
  rw [order_bracket, ← add_assoc]
  have split : Finset.Ico lo (lo + base.order + gen.order) =
      Finset.Ico lo (lo + base.order) ∪
        Finset.Ico (lo + base.order) (lo + base.order + gen.order) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have disj : Disjoint (Finset.Ico lo (lo + base.order))
      (Finset.Ico (lo + base.order) (lo + base.order + gen.order)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ico] at hi1 hi2
    omega
  rw [split, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disj)]

end BCHTree

/-- Legal cuts of the internal generator edges, indexed by total stopped order
and the exact set of retained denominator spans. At a bracket the base is
always traversed. Stopping the generator charges its full order and ends
that branch. Keeping it records its span and traverses both children. -/
inductive InternalCut {α : Type*} : (lo : ℕ) → BCHTree α → ℕ → Finset (Finset ℕ) → Prop
  | leaf (lo : ℕ) (x : α) : InternalCut lo (.leaf x) 0 ∅
  | stop {lo b B} {base gen : BCHTree α} :
      InternalCut lo base b B →
      InternalCut lo (.bracket base gen) (b + gen.order) B
  | keep {lo b g B G} {base gen : BCHTree α} :
      InternalCut lo base b B → InternalCut (lo + base.order) gen g G →
      InternalCut lo (.bracket base gen) (b + g)
        (B ∪ insert (Finset.Ico (lo + base.order) (lo + base.order + gen.order)) G)

private theorem stopAllCut {α : Type*} (lo : ℕ) (t : BCHTree α) :
    InternalCut lo t (t.order - 1) ∅ := by
  induction t with
  | leaf x => exact .leaf lo x
  | bracket base gen ih _ =>
    have hb := base.order_pos
    rw [BCHTree.order_bracket, show base.order + gen.order - 1 =
      base.order - 1 + gen.order by omega]
    exact .stop ih

/-- Internal pruning data on leaf positions `[lo, lo + t.order)`, before attaching
the outer denominator of the root. -/
structure InternalPruning {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α) where
  stopped : ℕ
  intervals : Finset (Finset ℕ)
  cut : InternalCut lo t stopped intervals
  pivot : Finset ℕ → ℕ
  conservation : stopped + intervals.card + 1 = t.order
  subset_span : ∀ J ∈ intervals, J ⊆ Finset.Ico lo (lo + t.order)
  laminar : ∀ J₁ ∈ intervals, ∀ J₂ ∈ intervals, Disjoint J₁ J₂ ∨ J₁ ⊆ J₂ ∨ J₂ ⊆ J₁
  pivot_mem : ∀ J ∈ intervals, pivot J ∈ J
  pivot_usable : ∀ J ∈ intervals, usable (pivot J) = true
  pivot_private : ∀ J ∈ intervals, ∀ W ∈ intervals, W ⊂ J → pivot J ∉ W

/-- Root-retained laminar pruning of `A(t)` (including the root interval `[lo, lo + t.order)`). -/
structure RootPruning {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α) where
  stopped : ℕ
  intervals : Finset (Finset ℕ)
  cut : ∃ inner, InternalCut lo t stopped inner ∧
    intervals = insert (Finset.Ico lo (lo + t.order)) inner
  pivot : Finset ℕ → ℕ
  root_mem : Finset.Ico lo (lo + t.order) ∈ intervals
  conservation : stopped + intervals.card = t.order
  subset_span : ∀ J ∈ intervals, J ⊆ Finset.Ico lo (lo + t.order)
  laminar : ∀ J₁ ∈ intervals, ∀ J₂ ∈ intervals, Disjoint J₁ J₂ ∨ J₁ ⊆ J₂ ∨ J₂ ⊆ J₁
  pivot_mem : ∀ J ∈ intervals, pivot J ∈ J
  pivot_usable : ∀ J ∈ intervals, usable (pivot J) = true
  pivot_private : ∀ J ∈ intervals, ∀ W ∈ intervals, W ⊂ J → pivot J ∉ W

/-- Stop all internal generators of `t`, leaving zero retained intervals. -/
def stopAllInternal {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α) :
    InternalPruning usable lo t where
  stopped := t.order - 1
  intervals := ∅
  cut := stopAllCut lo t
  pivot := fun _ => lo
  conservation := by have := t.order_pos; simp; omega
  subset_span := by simp
  laminar := by simp
  pivot_mem := by simp
  pivot_usable := by simp
  pivot_private := by simp

private theorem exists_usable_mem {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α)
    (hB : t.unusableCount usable lo < t.order) :
    ∃ p ∈ Finset.Ico lo (lo + t.order), usable p = true := by
  by_contra hnone
  push Not at hnone
  have eq : (Finset.Ico lo (lo + t.order)).filter (fun i => !usable i) =
      Finset.Ico lo (lo + t.order) := by
    apply Finset.filter_true_of_mem
    intro i hi
    have := hnone i hi
    cases h : usable i <;> simp_all
  have hcard : t.unusableCount usable lo = t.order := by
    unfold BCHTree.unusableCount
    rw [eq]
    simp
  omega

/-- Inductive core of A Thm 37.1: whenever `t` contains at least one usable leaf
(`B < n`), there is an internal pruning with `stopped ≤ (1 + R) * B` that leaves
at least one usable leaf outside all retained intervals. -/
theorem exists_internal_pruning {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α)
    {R : ℝ} (hR : 0 ≤ R) (hratio : t.BoundedRatio R)
    (hB : t.unusableCount usable lo < t.order) :
    ∃ (P : InternalPruning usable lo t) (p : ℕ),
      p ∈ Finset.Ico lo (lo + t.order) ∧ usable p = true ∧
      (∀ W ∈ P.intervals, p ∉ W) ∧
      (P.stopped : ℝ) ≤ (1 + R) * (t.unusableCount usable lo : ℝ) := by
  induction t generalizing lo with
  | leaf x =>
    obtain ⟨p, hp, hu⟩ := exists_usable_mem usable lo (.leaf x) hB
    refine ⟨stopAllInternal usable lo (.leaf x), p, hp, hu, by simp [stopAllInternal], ?_⟩
    simp [stopAllInternal, BCHTree.order_leaf]
    positivity
  | bracket base gen ih_base ih_gen =>
    rcases hratio with ⟨hgen_le, hr_base, hr_gen⟩
    have hB_split := BCHTree.unusableCount_bracket usable lo base gen
    let lo_g := lo + base.order
    have span_sub_left : Finset.Ico lo lo_g ⊆ Finset.Ico lo (lo + (BCHTree.bracket base gen).order) := by
      intro i hi
      simp only [Finset.mem_Ico, BCHTree.order_bracket, lo_g] at hi ⊢
      omega
    have span_sub_right : Finset.Ico lo_g (lo_g + gen.order) ⊆
        Finset.Ico lo (lo + (BCHTree.bracket base gen).order) := by
      intro i hi
      simp only [Finset.mem_Ico, BCHTree.order_bracket, lo_g] at hi ⊢
      omega
    have span_disj : Disjoint (Finset.Ico lo lo_g) (Finset.Ico lo_g (lo_g + gen.order)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Ico, lo_g] at hi1 hi2
      omega
    by_cases hb_lt : base.unusableCount usable lo < base.order
    · obtain ⟨Pb, pb, hpb_mem, hpb_u, hpb_free, hpb_cost⟩ :=
        ih_base lo hr_base hb_lt
      by_cases hg_lt : gen.unusableCount usable lo_g < gen.order
      · -- Case 1: both `base` and `gen` have usable leaves; retain `A(gen)`.
        obtain ⟨Pg, pg, hpg_mem, hpg_u, hpg_free, hpg_cost⟩ :=
          ih_gen lo_g hr_gen hg_lt
        let Jg := Finset.Ico lo_g (lo_g + gen.order)
        have hJg_not_Pb : Jg ∉ Pb.intervals := by
          intro hmem
          have hsub := Pb.subset_span Jg hmem
          have hlo : lo_g ∈ Jg := by
            simp only [Jg, Finset.mem_Ico]
            have := gen.order_pos
            omega
          have := hsub hlo
          simp only [Finset.mem_Ico, lo_g] at this
          omega
        have hJg_not_Pg : Jg ∉ Pg.intervals := by
          intro hmem
          exact hpg_free Jg hmem hpg_mem
        have hdisj_sets : Disjoint Pb.intervals (insert Jg Pg.intervals) := by
          rw [Finset.disjoint_left]
          intro J hJ1 hJ2
          have hsub1 := Pb.subset_span J hJ1
          rcases Finset.mem_insert.mp hJ2 with rfl | hJ2'
          · exact hJg_not_Pb hJ1
          · have hsub2 := Pg.subset_span J hJ2'
            have hne : J.Nonempty := ⟨Pb.pivot J, Pb.pivot_mem J hJ1⟩
            obtain ⟨z, hz⟩ := hne
            exact Finset.disjoint_left.mp span_disj (hsub1 hz) (hsub2 hz)
        let piv (J : Finset ℕ) : ℕ :=
          if J ∈ Pb.intervals then Pb.pivot J
          else if J = Jg then pg
          else Pg.pivot J
        have hpiv_Pb (J : Finset ℕ) (hJ : J ∈ Pb.intervals) : piv J = Pb.pivot J :=
          ite_eq_left hJ
        have hpiv_Jg : piv Jg = pg := by
          dsimp [piv]
          rw [ite_eq_right hJg_not_Pb, ite_eq_left rfl]
        have hpiv_Pg (J : Finset ℕ) (hJ : J ∈ Pg.intervals) : piv J = Pg.pivot J := by
          have hn1 : J ∉ Pb.intervals :=
            Finset.disjoint_right.mp hdisj_sets (Finset.mem_insert_of_mem hJ)
          have hn2 : J ≠ Jg := fun e => hJg_not_Pg (e ▸ hJ)
          dsimp [piv]
          rw [ite_eq_right hn1, ite_eq_right hn2]
        let P : InternalPruning usable lo (.bracket base gen) := {
          stopped := Pb.stopped + Pg.stopped
          intervals := Pb.intervals ∪ insert Jg Pg.intervals
          cut := .keep Pb.cut Pg.cut
          pivot := piv
          conservation := by
            rw [Finset.card_union_of_disjoint hdisj_sets,
              Finset.card_insert_of_notMem hJg_not_Pg, BCHTree.order_bracket]
            have c1 := Pb.conservation
            have c2 := Pg.conservation
            omega
          subset_span := by
            intro J hJ
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · exact (Pb.subset_span J hJ).trans span_sub_left
            · rcases Finset.mem_insert.mp hJ with rfl | hJ
              · exact span_sub_right
              · exact (Pg.subset_span J hJ).trans span_sub_right
          laminar := by
            intro J1 h1 J2 h2
            rcases Finset.mem_union.mp h1 with h1 | h1 <;>
              rcases Finset.mem_union.mp h2 with h2 | h2
            · exact Pb.laminar J1 h1 J2 h2
            · left
              have s1 := Pb.subset_span J1 h1
              have s2 : J2 ⊆ Jg := by
                rcases Finset.mem_insert.mp h2 with rfl | h2
                · exact Finset.Subset.refl _
                · exact Pg.subset_span J2 h2
              exact Disjoint.mono s1 s2 span_disj
            · left
              have s2 := Pb.subset_span J2 h2
              have s1 : J1 ⊆ Jg := by
                rcases Finset.mem_insert.mp h1 with rfl | h1
                · exact Finset.Subset.refl _
                · exact Pg.subset_span J1 h1
              exact (Disjoint.mono s2 s1 span_disj).symm
            · rcases Finset.mem_insert.mp h1 with rfl | h1 <;>
                rcases Finset.mem_insert.mp h2 with rfl | h2
              · right; left; exact Finset.Subset.refl _
              · right; right; exact Pg.subset_span J2 h2
              · right; left; exact Pg.subset_span J1 h1
              · exact Pg.laminar J1 h1 J2 h2
          pivot_mem := by
            intro J hJ
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · rw [hpiv_Pb J hJ]; exact Pb.pivot_mem J hJ
            · rcases Finset.mem_insert.mp hJ with rfl | hJ
              · rw [hpiv_Jg]; exact hpg_mem
              · rw [hpiv_Pg J hJ]; exact Pg.pivot_mem J hJ
          pivot_usable := by
            intro J hJ
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · rw [hpiv_Pb J hJ]; exact Pb.pivot_usable J hJ
            · rcases Finset.mem_insert.mp hJ with rfl | hJ
              · rw [hpiv_Jg]; exact hpg_u
              · rw [hpiv_Pg J hJ]; exact Pg.pivot_usable J hJ
          pivot_private := by
            intro J hJ W hW hssub
            have ⟨z, hzW⟩ : W.Nonempty := by
              rcases Finset.mem_union.mp hW with hW' | hW'
              · exact ⟨Pb.pivot W, Pb.pivot_mem W hW'⟩
              · rcases Finset.mem_insert.mp hW' with rfl | hW'
                · exact ⟨pg, hpg_mem⟩
                · exact ⟨Pg.pivot W, Pg.pivot_mem W hW'⟩
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · rw [hpiv_Pb J hJ]
              rcases Finset.mem_union.mp hW with hW | hW
              · exact Pb.pivot_private J hJ W hW hssub
              · exfalso
                have sW : W ⊆ Jg := by
                  rcases Finset.mem_insert.mp hW with rfl | hW
                  · exact Finset.Subset.refl _
                  · exact Pg.subset_span W hW
                exact Finset.disjoint_left.mp span_disj (Pb.subset_span J hJ (hssub.1 hzW)) (sW hzW)
            · rcases Finset.mem_insert.mp hJ with rfl | hJ
              · rw [hpiv_Jg]
                rcases Finset.mem_union.mp hW with hW | hW
                · exfalso
                  exact Finset.disjoint_left.mp span_disj (Pb.subset_span W hW hzW) (hssub.1 hzW)
                · rcases Finset.mem_insert.mp hW with rfl | hW
                  · exact (hssub.2 (Finset.Subset.refl _)).elim
                  · exact hpg_free W hW
              · rw [hpiv_Pg J hJ]
                rcases Finset.mem_union.mp hW with hW | hW
                · exfalso
                  exact Finset.disjoint_left.mp span_disj
                    (Pb.subset_span W hW hzW) (Pg.subset_span J hJ (hssub.1 hzW))
                · rcases Finset.mem_insert.mp hW with rfl | hW
                  · exfalso
                    exact hJg_not_Pg (by
                      have heq : Jg = J := Finset.Subset.antisymm hssub.1 (Pg.subset_span J hJ)
                      exact heq ▸ hJ)
                  · exact Pg.pivot_private J hJ W hW hssub
        }
        refine ⟨P, pb, span_sub_left hpb_mem, hpb_u, ?_, ?_⟩
        · intro W hW
          rcases Finset.mem_union.mp hW with hW | hW
          · exact hpb_free W hW
          · have sW : W ⊆ Jg := by
              rcases Finset.mem_insert.mp hW with rfl | hW
              · exact Finset.Subset.refl _
              · exact Pg.subset_span W hW
            exact fun hmem => Finset.disjoint_left.mp span_disj hpb_mem (sW hmem)
        · rw [hB_split]
          dsimp [P, lo_g] at hpg_cost ⊢
          push_cast
          linarith
      · -- Case 2: `base` has a usable leaf, `gen` has none; stop `A(gen)` whole.
        have hg_eq : gen.unusableCount usable lo_g = gen.order :=
          le_antisymm (gen.unusableCount_le_order usable lo_g) (not_lt.mp hg_lt)
        let P : InternalPruning usable lo (.bracket base gen) := {
          stopped := Pb.stopped + gen.order
          intervals := Pb.intervals
          cut := .stop Pb.cut
          pivot := Pb.pivot
          conservation := by
            rw [BCHTree.order_bracket]
            have := Pb.conservation
            omega
          subset_span := fun J hJ => (Pb.subset_span J hJ).trans span_sub_left
          laminar := Pb.laminar
          pivot_mem := Pb.pivot_mem
          pivot_usable := Pb.pivot_usable
          pivot_private := Pb.pivot_private
        }
        refine ⟨P, pb, span_sub_left hpb_mem, hpb_u, hpb_free, ?_⟩
        dsimp [P, lo_g] at hg_eq ⊢
        rw [hB_split, hg_eq]
        push_cast
        have hnn : (0 : ℝ) ≤ R * (gen.order : ℝ) := by positivity
        linarith
    · -- Case 3: `base` has no usable leaves (`B(base) = n(base)`), so `gen` must have one;
      -- stop all internal generators of `base` and stop `A(gen)` whole, exposing `gen`'s leaf.
      have hb_eq : base.unusableCount usable lo = base.order :=
        le_antisymm (base.unusableCount_le_order usable lo) (not_lt.mp hb_lt)
      have hg_lt : gen.unusableCount usable lo_g < gen.order := by
        dsimp [lo_g]
        rw [hB_split, hb_eq, BCHTree.order_bracket] at hB
        omega
      obtain ⟨pg, hpg_mem, hpg_u⟩ := exists_usable_mem usable lo_g gen hg_lt
      let P := stopAllInternal usable lo (.bracket base gen)
      refine ⟨P, pg, span_sub_right hpg_mem, hpg_u, by simp [P, stopAllInternal], ?_⟩
      change (((BCHTree.bracket base gen).order - 1 : ℕ) : ℝ) ≤ _
      rw [hB_split, hb_eq, BCHTree.order_bracket]
      have hpos := base.order_pos
      have hcast : ((base.order + gen.order - 1 : ℕ) : ℝ) =
          (base.order : ℝ) + (gen.order : ℝ) - 1 := by
        have h1 : 1 ≤ base.order + gen.order := by omega
        rw [Nat.cast_sub h1]
        push_cast
        rfl
      rw [hcast]
      push_cast
      have hnn : (0 : ℝ) ≤ (1 + R) * (gen.unusableCount usable (lo + base.order) : ℝ) := by
        positivity
      linarith

/-- Full root-retained private-pivot pruning (A Thm 37.1). -/
theorem exists_private_pruning {α : Type*} (usable : ℕ → Bool) (lo : ℕ) (t : BCHTree α)
    {R : ℝ} (hR : 0 ≤ R) (hratio : t.BoundedRatio R)
    (hB : t.unusableCount usable lo < t.order) :
    ∃ P : RootPruning usable lo t,
      (P.stopped : ℝ) ≤ (1 + R) * (t.unusableCount usable lo : ℝ) := by
  obtain ⟨Pi, p, hp_mem, hp_u, hp_free, hcost⟩ :=
    exists_internal_pruning usable lo t hR hratio hB
  let Jroot := Finset.Ico lo (lo + t.order)
  have hnot : Jroot ∉ Pi.intervals := fun hmem => hp_free Jroot hmem hp_mem
  let piv (J : Finset ℕ) : ℕ := if J = Jroot then p else Pi.pivot J
  refine ⟨{
    stopped := Pi.stopped
    intervals := insert Jroot Pi.intervals
    cut := ⟨Pi.intervals, Pi.cut, rfl⟩
    pivot := piv
    root_mem := Finset.mem_insert_self _ _
    conservation := by
      rw [Finset.card_insert_of_notMem hnot]
      exact Pi.conservation
    subset_span := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · exact Finset.Subset.refl _
      · exact Pi.subset_span J hJ
    laminar := by
      intro J1 h1 J2 h2
      rcases Finset.mem_insert.mp h1 with rfl | h1 <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2
      · right; left; exact Finset.Subset.refl _
      · right; right; exact Pi.subset_span J2 h2
      · right; left; exact Pi.subset_span J1 h1
      · exact Pi.laminar J1 h1 J2 h2
    pivot_mem := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · simp [piv]; exact hp_mem
      · have hne : J ≠ Jroot := fun e => hnot (e ▸ hJ)
        simp [piv, hne, Pi.pivot_mem J hJ]
    pivot_usable := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · simp [piv, hp_u]
      · have hne : J ≠ Jroot := fun e => hnot (e ▸ hJ)
        simp [piv, hne, Pi.pivot_usable J hJ]
    pivot_private := by
      intro J hJ W hW hssub
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · simp only [piv, ↓reduceIte]
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact (hssub.2 (Finset.Subset.refl _)).elim
        · exact hp_free W hW
      · have hne : J ≠ Jroot := fun e => hnot (e ▸ hJ)
        simp only [piv, hne, ↓reduceIte]
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact (hssub.2 (Pi.subset_span J hJ)).elim
        · exact Pi.pivot_private J hJ W hW hssub
  }, hcost⟩

/-- Distinct retained intervals have distinct private pivots. -/
theorem RootPruning.pivot_injOn {α : Type*} {usable : ℕ → Bool} {lo : ℕ} {t : BCHTree α}
    (P : RootPruning usable lo t) : Set.InjOn P.pivot P.intervals := by
  intro J1 h1 J2 h2 eq
  rcases P.laminar J1 h1 J2 h2 with hdisj | hsub12 | hsub21
  · exfalso
    exact Finset.disjoint_left.mp hdisj (P.pivot_mem J1 h1) (eq ▸ P.pivot_mem J2 h2)
  · by_contra hne
    have hssub : J1 ⊂ J2 := ssubset_of_subset_of_ne hsub12 hne
    exact P.pivot_private J2 h2 J1 h1 hssub (eq ▸ P.pivot_mem J1 h1)
  · by_contra hne
    have hssub : J2 ⊂ J1 := ssubset_of_subset_of_ne hsub21 (Ne.symm hne)
    exact P.pivot_private J1 h1 J2 h2 hssub (eq.symm ▸ P.pivot_mem J2 h2)

/-- Keeping the attached generator would force the root pivot onto the
unusable singleton base. -/
theorem short_unusable_base_excludes_gen_interval {α : Type*} (usable : ℕ → Bool)
    (x₀ : α) (gen : BCHTree α) (hunusable : usable 0 = false)
    (P : RootPruning usable 0 (.bracket (.leaf x₀) gen)) :
    Finset.Ico 1 (1 + gen.order) ∉ P.intervals := by
  intro hgen_mem
  let Jroot := Finset.Ico 0 (0 + (BCHTree.bracket (.leaf x₀) gen).order)
  let Jgen := Finset.Ico 1 (1 + gen.order)
  have hroot_eq : Jroot = Finset.Ico 0 (1 + gen.order) := by
    simp [Jroot, BCHTree.order_bracket, BCHTree.order_leaf]
  have hssub : Jgen ⊂ Jroot := by
    rw [hroot_eq, ssubset_iff_subset_ne]
    refine ⟨Finset.Ico_subset_Ico (by omega) le_rfl, ?_⟩
    intro heq
    have h0 : 0 ∈ Finset.Ico 0 (1 + gen.order) := by
      simp only [Finset.mem_Ico]
      have := gen.order_pos
      omega
    have := heq ▸ h0
    simp [Jgen] at this
  have hp_mem : P.pivot Jroot ∈ Finset.Ico 0 (1 + gen.order) :=
    hroot_eq ▸ P.pivot_mem Jroot P.root_mem
  have hp_not : P.pivot Jroot ∉ Jgen :=
    P.pivot_private Jroot P.root_mem Jgen hgen_mem hssub
  have hp_zero : P.pivot Jroot = 0 := by
    simp only [Finset.mem_Ico, Jgen] at hp_mem hp_not
    omega
  have hu := P.pivot_usable Jroot P.root_mem
  rw [hp_zero, hunusable] at hu
  exact Bool.false_ne_true hu

/-- An unusable singleton base forces the entire attached generator to be
charged, regardless of where its usable leaves lie. -/
theorem short_base_forces_stop {α : Type*} (usable : ℕ → Bool)
    (x₀ : α) (gen : BCHTree α) (hunusable : usable 0 = false)
    (P : RootPruning usable 0 (.bracket (.leaf x₀) gen)) : gen.order ≤ P.stopped := by
  have hexcl := short_unusable_base_excludes_gen_interval usable x₀ gen hunusable P
  obtain ⟨inner, hcut, heq⟩ := P.cut
  generalize hs : P.stopped = s at hcut ⊢
  cases hcut with
  | stop => omega
  | keep =>
    exfalso
    apply hexcl
    rw [heq]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    simpa only [BCHTree.order_leaf, zero_add] using
      (Finset.mem_insert_self (Finset.Ico 1 (1 + gen.order)) _)

/-- E2 survival bound for short block-free classes (`7 * n ≤ 8 * |visited|`)
under the `15 / 8` order-cutoff ratio and `K = 32` load reservation:
at most `(1495 / 2048) * n` flips are stopped (`θ = 1495 / 2048 < 3 / 4`), and
at least `n / 4` private-pivot denominators survive. -/
theorem short_class_pruning_of_reserved (t : BCHTree ℤ) (bad : Finset ℤ)
    (hH_sub : bad ⊆ GraphPivotReservation.onceVisited t.leaves.get)
    (hover : 32 * bad.card ≤ t.order - (GraphPivotReservation.visited t.leaves.get).card)
    (hratio : t.BoundedRatio (15 / 8))
    (hshort : 7 * t.order ≤ 8 * (GraphPivotReservation.visited t.leaves.get).card) :
    let v : Fin t.order → ℤ := t.leaves.get
    let goodSites := GraphPivotReservation.onceVisited v \
      bad
    let usable (i : ℕ) : Bool :=
      if h : i < t.order then decide (v ⟨i, h⟩ ∈ goodSites) else false
    ∃ P : RootPruning usable 0 t,
      (P.stopped : ℝ) ≤ (1495 / 2048 : ℝ) * (t.order : ℝ) ∧
      t.order ≤ 4 * P.intervals.card := by
  intro v goodSites usable
  change 7 * t.order ≤ 8 * (GraphPivotReservation.visited v).card at hshort
  change bad ⊆ GraphPivotReservation.onceVisited v at hH_sub
  change 32 * bad.card ≤ t.order - (GraphPivotReservation.visited v).card at hover
  have hrep := GraphPivotReservation.repeated_flips_le v
  have hV_le : (GraphPivotReservation.visited v).card ≤ t.order :=
    Finset.card_image_le.trans_eq (by simp)
  have hgood_card : goodSites.card =
      (GraphPivotReservation.onceVisited v).card -
        bad.card := by
    dsimp [goodSites]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub]
  -- Map each site `z ∈ goodSites` to its unique flip index `j : Fin t.order`.
  have hinj_good : ∀ z ∈ goodSites, ∃ j : Fin t.order, v j = z := by
    intro z hz
    have hvis : z ∈ GraphPivotReservation.visited v :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvis
    exact ⟨j, hj⟩
  let idxOf (z : ℤ) : ℕ :=
    if hz : z ∈ goodSites then (hinj_good z hz).choose.val else 0
  have hidx_mem : Set.MapsTo idxOf goodSites
      ((Finset.Ico 0 t.order).filter (fun i => usable i)) := by
    intro z hz
    have hz' : z ∈ goodSites := Finset.mem_coe.mp hz
    let j := (hinj_good z hz').choose
    have hj : v j = z := (hinj_good z hz').choose_spec
    have hidx : idxOf z = j.val := by simp [idxOf, hz', j]
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hidx ▸ j.isLt⟩, ?_⟩
    simp [usable, hidx, hj, hz']
  have hidx_inj : Set.InjOn idxOf goodSites := by
    intro z1 hz1 z2 hz2 eq
    have hz1' : z1 ∈ goodSites := Finset.mem_coe.mp hz1
    have hz2' : z2 ∈ goodSites := Finset.mem_coe.mp hz2
    have hj1 : v (hinj_good z1 hz1').choose = z1 := (hinj_good z1 hz1').choose_spec
    have hj2 : v (hinj_good z2 hz2').choose = z2 := (hinj_good z2 hz2').choose_spec
    dsimp only [idxOf] at eq
    simp only [hz1', hz2', ↓reduceDIte] at eq
    have hfeq : (hinj_good z1 hz1').choose = (hinj_good z2 hz2').choose := Fin.ext eq
    rw [← hj1, ← hj2, hfeq]
  have husable_ge : goodSites.card ≤
      ((Finset.Ico 0 t.order).filter (fun i => usable i)).card :=
    Finset.card_le_card_of_injOn idxOf hidx_mem hidx_inj
  have hpart : t.unusableCount usable 0 +
      ((Finset.Ico 0 t.order).filter (fun i => usable i)).card = t.order := by
    unfold BCHTree.unusableCount
    rw [zero_add, ← Finset.card_union_of_disjoint]
    · have hunion : ((Finset.Ico 0 t.order).filter fun i => !usable i) ∪
          ((Finset.Ico 0 t.order).filter fun i => usable i) = Finset.Ico 0 t.order := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
        cases usable i <;> simp
      rw [hunion]
      simp
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      rw [h2] at h1
      exact Bool.false_ne_true h1
  have hB_nat : 32 * t.unusableCount usable 0 ≤
      65 * (t.order - (GraphPivotReservation.visited v).card) := by
    have hH_le : bad.card ≤
        (GraphPivotReservation.onceVisited v).card := Finset.card_le_card hH_sub
    omega
  have hhn : 1 ≤ t.order := t.order_pos
  have hB_256 : 256 * t.unusableCount usable 0 ≤ 65 * t.order := by omega
  have hB_lt : t.unusableCount usable 0 < t.order := by omega
  obtain ⟨P, hcost⟩ := exists_private_pruning usable 0 t (by norm_num) hratio hB_lt
  have hB_real : (t.unusableCount usable 0 : ℝ) ≤ (65 / 256 : ℝ) * (t.order : ℝ) := by
    have hcast : (256 : ℝ) * (t.unusableCount usable 0 : ℝ) ≤ 65 * (t.order : ℝ) := by
      exact_mod_cast hB_256
    linarith
  have hstop_bound : (P.stopped : ℝ) ≤ (1495 / 2048 : ℝ) * (t.order : ℝ) := by
    calc
      (P.stopped : ℝ) ≤ (1 + 15 / 8 : ℝ) * (t.unusableCount usable 0 : ℝ) := hcost
      _ ≤ (23 / 8 : ℝ) * ((65 / 256 : ℝ) * (t.order : ℝ)) := by
        nlinarith [hB_real]
      _ = (1495 / 2048 : ℝ) * (t.order : ℝ) := by ring
  have hcons := P.conservation
  have hstop_nat : 2048 * P.stopped ≤ 1495 * t.order := by
    have hmul : (2048 : ℝ) * (P.stopped : ℝ) ≤ 1495 * (t.order : ℝ) := by linarith
    exact_mod_cast hmul
  refine ⟨P, hstop_bound, ?_⟩
  omega

theorem short_class_pruning (t : BCHTree ℤ) {μ : ℝ} (hμ : 0 < μ)
    (hratio : t.BoundedRatio (15 / 8))
    (hshort : 7 * t.order ≤ 8 * (GraphPivotReservation.visited t.leaves.get).card) :
    let v : Fin t.order → ℤ := t.leaves.get
    let goodSites := GraphPivotReservation.onceVisited v \
      GraphPivotReservation.overloadedPivots v μ 32
    let usable (i : ℕ) : Bool :=
      if h : i < t.order then decide (v ⟨i, h⟩ ∈ goodSites) else false
    ∃ P : RootPruning usable 0 t,
      (P.stopped : ℝ) ≤ (1495 / 2048 : ℝ) * (t.order : ℝ) ∧
      t.order ≤ 4 * P.intervals.card := by
  exact short_class_pruning_of_reserved t _ (Finset.filter_subset ..)
    (GraphPivotReservation.card_overloadedPivots_le t.leaves.get hμ 32) hratio hshort

end ImbrieModel.GraphPrivatePruning
