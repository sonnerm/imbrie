import imbrie.I1FTens
import imbrie.I1FRun
import imbrie.I1KSplitAux
import imbrie.I1KSplit
import imbrie.I1WPrim
import imbrie.I1VFrame

/-!
# I1KState: the split agreement in the form a cover of `𝔚` reads it (task K-1, the bridge)

Worker T6, round I1c; log `imbrie/I1K_log.md` §2.5. `I1KSplit.split_agree` for an interface state is
restated for a list of cores (`TmapL`, the body of `I1FRun.Tmap`; the form of T5's
`I1TCover.SplitAgree`, whose cores are the register's cores meeting `Λ` and whose units `coreUnits F gt`
include the cores not meeting `Λ`), and the hypotheses that T3's frame facts give are derived:

* **`splitL_agree`**: `TmapL par cl (S^*WS) = S^* smear(cs, W) S` when `cl.map (B, χ)` is `cs` with the
  units without site removed (`wt_filter`, `smear_filter`: such a unit has factor `1`), the `B` disjoint,
  the frame controlled by the free sites, `CtlOK`, and `CoreOK` for every core;
* `units_regIn`: the `hcs` of `splitL_agree` for the register's cores (`coreUnits`);
* `frame_free`: the free-site hypothesis from `I1VFrame.FBf` (T3's (F-b) at free sites, along `wRun`
  without hypothesis: `I1VAlong.wRun_FBf`).

The gap clause and the frame clause of `CoreOK` are not T3 predicates; the second is necessary
(`I1KCE.not_coreOK_C`). Their status along `wRun`: `I1K_log.md` §2.5.
-/

set_option autoImplicit false

noncomputable section

namespace I1KState

open Matrix MBL I1FTens I1FRun I1KSplitAux I1KSplit I1WPrim PX.RS

variable {L : ℕ}

/-! ## The split over a list of cores, units without sites -/

/-- The interface's split over a list of cores (the body of `I1FRun.Tmap`, read off a list; the form
of `I1TCover.TmapL`). -/
def TmapL (par : Params) (cl : List (Core L)) (W : Op L) : Op L :=
  Tlist par cl (pinch (Finset.univ.filter fun i => ∀ P ∈ cl, i ∉ P.B) W)

theorem Tmap_eq_TmapL (par : Params) (s : St L) : Tmap par s = TmapL par (cores s) := rfl

theorem fU_empty (c : Finset (Fin L) × ℝ) (hc : ¬ c.1.Nonempty) (z ℓ : Config L) : fU c z ℓ = 1 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  unfold fU agree
  rw [hc, ite_eq_left (fun i hi => absurd hi (Finset.notMem_empty i)), Finset.card_empty, pow_zero,
    div_one]
  ring

/-- A unit with no site does not change the weights. -/
theorem wt_filter (cs : Units L) (z ℓ : Config L) :
    wt (cs.filter fun c => decide c.1.Nonempty) z ℓ = wt cs z ℓ := by
  rw [wt_eq, wt_eq]
  congr 1
  · induction cs with
    | nil => rfl
    | cons c cs ih =>
      by_cases hc : c.1.Nonempty
      · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using hc), List.map_cons, List.prod_cons, ih,
          fU_empty c hc, one_mul]
  · congr 1
    ext i
    simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
      decide_eq_true_eq, and_imp]
    constructor
    · intro h c hc hic
      exact h c hc ⟨i, hic⟩ hic
    · intro h c hc _ hic
      exact h c hc hic

theorem smear_filter (cs : Units L) (W : Op L) :
    smear (cs.filter fun c => decide c.1.Nonempty) W = smear cs W := by
  unfold smear
  simp only [wt_filter]

/-- The interface state whose reference is exactly the cores `cl`. -/
def stOf (cl : List (Core L)) : St L := ⟨cl.map Item.core, ∅, ∅, 1⟩

theorem cores_stOf (cl : List (Core L)) : cores (stOf cl) = cl := by
  unfold cores stOf
  induction cl with
  | nil => rfl
  | cons P cl ih =>
    rw [List.map_cons, List.filterMap_cons]
    simp only [Item.core?]
    rw [ih]

/-- **The split agreement over a list of cores** (the form of T5's `I1TCover.SplitAgree`): for every
unitary frame, if the cores' `(B, χ)` are the units with nonempty sets (units without site, i.e.
cores not meeting `Λ`, are allowed in `cs`: their factor in the weights is `1`), the `B` are pairwise
disjoint, the frame is controlled by the free sites, the controls are free or older (`CtlOK`), and
every core is `CoreOK`, then the interface's split of every physical value is the physical value of
`smear`. -/
theorem splitL_agree (par : Params) (cl : List (Core L)) (Sf : unitaryGroup (Config L) ℂ)
    (cs : Units L) (hcs : cl.map (fun P => (P.B, P.χ)) = cs.filter fun c => decide c.1.Nonempty)
    (hdisj : cl.Pairwise fun P Q => Disjoint P.B Q.B)
    (hfree : ∀ i, (∀ P ∈ cl, i ∉ P.B) → Commute (Sf : Op L) (Zs i))
    (hctl : CtlOK (Finset.univ.filter fun i => ∀ P ∈ cl, i ∉ P.B) cl)
    (hok : ∀ P ∈ cl, CoreOK Sf P) (W : Op L) :
    TmapL par cl (physU Sf W) = physU Sf (smear cs W) := by
  have hfr : free (stOf cl) = Finset.univ.filter fun i => ∀ P ∈ cl, i ∉ P.B := by
    unfold free
    rw [cores_stOf]
  have h := split_agree par (stOf cl) Sf (cs.filter fun c => decide c.1.Nonempty)
    (by rw [cores_stOf]; exact hcs)
    (by rw [← hcs]; exact List.pairwise_map.mpr hdisj)
    (by
      rw [hfr]
      intro i hi
      exact hfree i (Finset.mem_filter.mp hi).2)
    (by rw [hfr, cores_stOf]; exact hctl)
    (by rw [cores_stOf]; exact hok) W
  rw [smear_filter, Tmap_eq_TmapL, cores_stOf] at h
  exact h

/-! ## Where the hypotheses come from on a Lean state -/

/-- The units of the register cores that meet `Λ` are the units of `coreUnits` with nonempty sets
(the `hcs` of `splitL_agree` for T5's `coreList`, whose `(B, χ)` are `(clip L iv, (gt iv).1)`). -/
theorem units_regIn (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) :
    (F.cores.filter fun Pc => decide (clip L Pc.iv).Nonempty).map
      (fun Pc => (clip L Pc.iv, (gt Pc.iv).1)) =
      (coreUnits F gt : Units L).filter fun c => decide c.1.Nonempty := by
  unfold coreUnits
  rw [List.filter_map]
  rfl

/-- **(i) of `splitL_agree` from T3's (F-b) at the free sites** (`I1VFrame.FBf`, proved along `wRun`
without hypothesis: `I1VAlong.wRun_FBf`): the frame commutes with `Z_i` at every site in no core of
the register. -/
theorem frame_free (X : PX.State L) (F : PP.Reg) (h : I1VFrame.FBf X F) (i : Fin L)
    (hi : ∀ Pc ∈ F.cores, i ∉ clip L Pc.iv) : Commute (X.S : Op L) (Zs i) :=
  I1VFrame.S_commute X fun c => h c i hi

end I1KState
