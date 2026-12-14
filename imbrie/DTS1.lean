import imbrie.DTDefs

/-!
# DTS1 · item S1, `regOrd_commitBs` (DT round)

Helper file; the root statement is `PX.DT.regOrd_commitBs` in `DTStep.lean`. Imports `DTDefs`
only (not `DTStep`), so the root file can import this one without a cycle.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open PX.PW

theorem iv_meets_symm {I J : PP.Iv} (h : I.Meets J) : J.Meets I := by
  unfold PP.Iv.Meets at *; omega

theorem iv_meets_of_sub {I J K : PP.Iv} (h : I.Sub J) (hm : I.Meets K) : J.Meets K := by
  unfold PP.Iv.Meets PP.Iv.Sub at *; omega

theorem regOrd_foldl (c : PP.StepCfg) :
    ∀ (l : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg), RegOrd R →
      (∀ q ∈ l, q.2.1.Sub q.2.2) →
      l.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2) →
      (∀ q ∈ l, ∀ P ∈ R.cores, P.guard.Meets q.2.1 → P.iv.Sub q.2.1) →
      RegOrd (l.foldl (fun R q => R.commitOne c q.1 q.2.1 q.2.2) R) := by
  intro l
  induction l with
  | nil => intro R hO _ _ _; exact hO
  | cons q l ih =>
    intro R hO hBS hP hA
    simp only [List.foldl_cons]
    apply ih
    · unfold RegOrd at *
      simp only [PP.Reg.commitOne]
      rw [List.pairwise_append]
      refine ⟨hO.sublist (List.filter_sublist), List.pairwise_singleton _ _, ?_⟩
      intro P hP' Q hQ
      rw [List.mem_singleton] at hQ
      subst hQ
      rw [List.mem_filter] at hP'
      intro hm
      have := hA q (List.mem_cons_self) P hP'.1 hm
      simp [this] at hP'
    · exact fun q' hq' => hBS q' (List.mem_cons_of_mem _ hq')
    · exact (List.pairwise_cons.1 hP).2
    · intro q' hq' P hPm hm
      simp only [PP.Reg.commitOne] at hPm
      rw [List.mem_append] at hPm
      rcases hPm with hPm | hPm
      · exact hA q' (List.mem_cons_of_mem _ hq') P (List.mem_filter.1 hPm).1 hm
      · rw [List.mem_singleton] at hPm
        subst hPm
        exfalso
        have h1 := (List.pairwise_cons.1 hP).1 q' hq'
        have h2 := iv_meets_of_sub (hBS q' (List.mem_cons_of_mem _ hq')) (iv_meets_symm hm)
        exact h1 (iv_meets_symm h2)

/-- **Item S1** (statement copy). -/
theorem regOrd_commitBs_aux {c : PP.StepCfg} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hC : I1TStep.ClockH F bs) (hO : RegOrd F) : RegOrd (I1OpStep.commitBs c F bs) := by
  apply regOrd_foldl c bs F hO hC.BS
  · rw [List.pairwise_iff_get]
    intro i j hij
    exact hC.apart i j (ne_of_lt hij)
  · exact fun q hq P hP hm => hC.absorb q hq P hP hm

end PX.DT
