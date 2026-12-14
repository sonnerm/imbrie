import imbrie.QPBXEncFChkFix
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QPLiveMSum · LIVE-MASS-R: the live list, the exchange of sums and the ply count

Roadmap leaf M2 (`QA_ROADMAP.md`), log `QP_LIVEM_log.md`. No existing file is edited.

`QPBXEncFChk.liveMassR cut N fr b e` pays, for every live shell (neither fresh nor terminal) and every
clock `t` of its life `[σ.clock, b)`, the whole runs of `N t` meeting its window `σ.S`. This file is
pure combinatorics (no run):

* `liveList cut fr b e`: the live shells of `e`, by occurrence, as `(σ.S, σ.clock, b)`;
* `liveMassR_eq_sum`: `liveMassR = Σ_{e ∈ liveList} Σ_{t ∈ [e.clock, e.b)} |runsMeet (N t) e.S|`;
* `liveSum_eq_sum_range`: if every `e.b ≤ T`, the sum is `Σ_{t < T} Σ_{e active at t} …` (exchange);
* `actSum_le_ply`: if every window lies in `U` and every site of `N t` is in the runs met by at most
  `D` active windows, the inner sum is `≤ D · |runsMeet (N t) U|` (ply count). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXT

namespace QPLiveM

open QPBXTC QPBXEncFChk

variable {L : ℕ}

/-- An entry of the live list: window, clock of the shell, clock of the enclosing shell. -/
abbrev Ent (L : ℕ) := Finset (Fin L) × ℕ × ℕ

/-- **The live shells of an expression** (by occurrence), in the recursion of `liveMassR`. -/
def liveList (cut : Note L → Bool) : Bool → ℕ → CEx L → List (Ent L)
  | _, _, .tex _ => []
  | _, _, .leaf _ _ => []
  | _, _, .res _ _ _ _ _ => []
  | fr, b, .pinch e => liveList cut fr b e
  | fr, b, .offd e => liveList cut fr b e
  | fr, b, .conj _ e => liveList cut fr b e
  | fr, b, .note m e => if cut m then [] else liveList cut fr b e
  | fr, b, .word _ s m sh =>
      liveList cut fr b s ++ (List.ofFn fun k : Fin m => liveList cut fr b (sh k)).flatten
  | fr, b, .shell σ _ _ p n _ cs =>
      ((if fr || decide (QPBXTCSel.nSh cut p = 0) then [] else [(σ.S, σ.clock, b)]) ++
        liveList cut false σ.clock p) ++
        (List.ofFn fun k : Fin n => liveList cut true σ.clock (cs k)).flatten

/-- What one live entry pays. -/
def pay (N : ℕ → Finset (Fin L)) (e : Ent L) : ℕ :=
  ∑ t ∈ Finset.Ico e.2.1 e.2.2, (runsMeet (N t) e.1).card

theorem sum_flatten_ofFn {m : ℕ} (f : Fin m → List (Ent L)) (g : Ent L → ℕ) :
    (((List.ofFn f).flatten).map g).sum = ∑ k : Fin m, ((f k).map g).sum := by
  simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The live mass is the sum over the live list.** -/
theorem liveMassR_eq_sum (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L),
      liveMassR cut N fr b e = ((liveList cut fr b e).map (pay N)).sum
  | _, _, .tex _ => rfl
  | _, _, .leaf _ _ => rfl
  | _, _, .res _ _ _ _ _ => rfl
  | fr, b, .pinch e => liveMassR_eq_sum cut N fr b e
  | fr, b, .offd e => liveMassR_eq_sum cut N fr b e
  | fr, b, .conj _ e => liveMassR_eq_sum cut N fr b e
  | fr, b, .note m e => by
      simp only [liveMassR, liveList]
      split_ifs
      · rfl
      · exact liveMassR_eq_sum cut N fr b e
  | fr, b, .word _ s m sh => by
      simp only [liveMassR, liveList, List.map_append, List.sum_append, sum_flatten_ofFn]
      rw [liveMassR_eq_sum cut N fr b s]
      congr 1
      exact Finset.sum_congr rfl fun k _ => liveMassR_eq_sum cut N fr b (sh k)
  | fr, b, .shell σ _ _ p n _ cs => by
      simp only [liveMassR, liveList, List.map_append, List.sum_append, sum_flatten_ofFn]
      rw [liveMassR_eq_sum cut N false σ.clock p]
      congr 1
      · congr 1
        split_ifs <;> simp [pay]
      · exact Finset.sum_congr rfl fun k _ => liveMassR_eq_sum cut N true σ.clock (cs k)

/-- Is the entry active at clock `t`? -/
def Act (t : ℕ) (e : Ent L) : Prop := e.2.1 ≤ t ∧ t < e.2.2

/-- What the entries active at `t` pay at `t`. -/
def actSum (N : ℕ → Finset (Fin L)) (t : ℕ) (l : List (Ent L)) : ℕ :=
  (l.map fun e => if Act t e then (runsMeet (N t) e.1).card else 0).sum

theorem pay_eq_range (N : ℕ → Finset (Fin L)) (T : ℕ) (e : Ent L) (he : e.2.2 ≤ T) :
    pay N e = ∑ t ∈ Finset.range T, if Act t e then (runsMeet (N t) e.1).card else 0 := by
  unfold pay
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  rw [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  unfold Act
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

/-- **Exchange of the sums.** -/
theorem liveSum_eq_sum_range (N : ℕ → Finset (Fin L)) (T : ℕ) :
    ∀ l : List (Ent L), (∀ e ∈ l, e.2.2 ≤ T) →
      (l.map (pay N)).sum = ∑ t ∈ Finset.range T, actSum N t l
  | [], _ => by simp [actSum]
  | e :: l, h => by
      simp only [List.map_cons, List.sum_cons, actSum]
      rw [pay_eq_range N T e (h e List.mem_cons_self),
        liveSum_eq_sum_range N T l fun e' he' => h e' (List.mem_cons_of_mem _ he'),
        ← Finset.sum_add_distrib]
      rfl

theorem runsMeet_mono (N : Finset (Fin L)) {S U : Finset (Fin L)} (h : S ⊆ U) :
    runsMeet N S ⊆ runsMeet N U := by
  intro x hx
  simp only [runsMeet, Finset.mem_filter] at hx ⊢
  obtain ⟨hxN, y, hy, hr⟩ := hx
  exact ⟨hxN, y, Finset.inter_subset_inter_right h hy, hr⟩

theorem ite_card_eq_sum {R RU : Finset (Fin L)} (hsub : R ⊆ RU) (p : Prop) :
    (if p then R.card else 0) = ∑ x ∈ RU, if (p ∧ x ∈ R) then 1 else 0 := by
  by_cases hp : p
  · simp only [hp, true_and, ite_true]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
    simp
  · simp [hp]

/-- The active sum as a sum over the sites of `runsMeet (N t) U`. -/
theorem actSum_eq_sites (N : ℕ → Finset (Fin L)) (t : ℕ) (U : Finset (Fin L)) :
    ∀ l : List (Ent L), (∀ e ∈ l, e.1 ⊆ U) →
      actSum N t l = ∑ x ∈ runsMeet (N t) U,
        l.countP (fun e => decide (Act t e ∧ x ∈ runsMeet (N t) e.1))
  | [], _ => by simp [actSum]
  | e :: l, h => by
      have ih := actSum_eq_sites N t U l fun e' he' => h e' (List.mem_cons_of_mem _ he')
      unfold actSum at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [ih, Finset.sum_add_distrib, add_comm,
        ite_card_eq_sum (runsMeet_mono (N t) (h e List.mem_cons_self)) (Act t e)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp

/-- **Ply count**: windows inside `U`, every site met by at most `D` active windows. -/
theorem actSum_le_ply (N : ℕ → Finset (Fin L)) (t : ℕ) (U : Finset (Fin L)) (l : List (Ent L))
    (hU : ∀ e ∈ l, e.1 ⊆ U) (D : ℕ)
    (hD : ∀ x : Fin L, l.countP (fun e => decide (Act t e ∧ x ∈ runsMeet (N t) e.1)) ≤ D) :
    actSum N t l ≤ D * (runsMeet (N t) U).card := by
  rw [actSum_eq_sites N t U l hU, mul_comm]
  calc _ ≤ ∑ _x ∈ runsMeet (N t) U, D := Finset.sum_le_sum fun x _ => hD x
    _ = _ := by simp

end QPLiveM
