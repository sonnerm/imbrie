import imbrie.QREB
import imbrie.QPBXEncF

/-! # QREB · W3: adjacency along the greedy linear extension `topoF` -/

open QPBXEncF

namespace QREB

section Topo

theorem pickMin_spec {k : ℕ} (a : Fin k → ℤ) :
    ∀ l : List (Fin k), l ≠ [] → ∃ x, pickMin a l = some x ∧ x ∈ l ∧ ∀ z ∈ l, a x ≤ a z
  | [], h => absurd rfl h
  | x :: xs, _ => by
      by_cases hxs : xs = []
      · subst hxs; simp [pickMin]
      · obtain ⟨y, hy, hym, hyl⟩ := pickMin_spec a xs hxs
        by_cases hlt : a y < a x
        · refine ⟨y, ?_, by simp [hym], ?_⟩
          · simp [pickMin, hy, hlt]
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact hlt.le
            · exact hyl z hz
        · refine ⟨x, ?_, by simp, ?_⟩
          · simp [pickMin, hy, hlt]
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact le_rfl
            · exact (not_lt.1 hlt).trans (hyl z hz)

theorem exists_noPred {k : ℕ} (e : Fin k → Fin k → Bool) (rk : Fin k → ℕ)
    (hrk : ∀ x y, e x y = true → rk x < rk y) (rest : List (Fin k)) (h : rest ≠ []) :
    ∃ m ∈ rest, ∀ j ∈ rest, e j m = false := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image rest.toFinset rk
    (by simpa [List.toFinset_nonempty_iff] using h)
  refine ⟨m, by simpa using hm, fun j hj => ?_⟩
  by_contra hc
  have := hrk j m (by simpa using hc)
  have := hmin j (by simpa using hj)
  omega

theorem topoAux_inv {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) (rk : Fin k → ℕ)
    (hrk : ∀ x y, e x y = true → rk x < rk y) :
    ∀ (f : ℕ) (rest : List (Fin k)), rest.Nodup → rest.length ≤ f →
      List.IsChain (fun x y => a x ≤ a y ∨ e x y = true) (topoAux e a f rest) ∧
      ∀ y, (topoAux e a f rest).head? = some y → y ∈ rest ∧ ∀ j ∈ rest, e j y = false
  | 0, rest, _, hl => by
      have : rest = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp [topoAux]
  | f + 1, rest, hnd, hl => by
      by_cases hr : rest = []
      · subst hr; simp [topoAux, pickMin]
      · set av := rest.filter fun j => rest.all fun j' => !e j' j with hav
        have hmem : ∀ j, j ∈ av ↔ j ∈ rest ∧ ∀ j' ∈ rest, e j' j = false := by
          intro j; simp [hav]
        have havne : av ≠ [] := by
          obtain ⟨m, hm, hmn⟩ := exists_noPred e rk hrk rest hr
          intro h0
          have := (hmem m).2 ⟨hm, hmn⟩
          rw [h0] at this; simp at this
        have hif : (if av = [] then rest else av) = av := by simp [havne]
        obtain ⟨x, hx, hxm, hxl⟩ := pickMin_spec a av havne
        have hstep : topoAux e a (f + 1) rest = x :: topoAux e a f (rest.erase x) := by
          simp only [topoAux]
          rw [← hav, hif, hx]
        have hxr := (hmem x).1 hxm
        have hnd' : (rest.erase x).Nodup := hnd.erase x
        have hlen : (rest.erase x).length ≤ f := by
          rw [List.length_erase_of_mem hxr.1]; omega
        obtain ⟨hch, hhd⟩ := topoAux_inv e a rk hrk f (rest.erase x) hnd' hlen
        rw [hstep]
        refine ⟨?_, ?_⟩
        · cases hT : topoAux e a f (rest.erase x) with
          | nil => exact List.isChain_singleton _
          | cons y T =>
              rw [hT] at hch hhd
              have hy := hhd y rfl
              refine List.IsChain.cons_cons ?_ hch
              have hyne : y ≠ x := by
                intro hyx; subst hyx
                exact (List.Nodup.mem_erase_iff hnd).1 hy.1 |>.1 rfl
              have hyr : y ∈ rest := List.mem_of_mem_erase hy.1
              by_cases hall : ∀ j' ∈ rest, e j' y = false
              · exact Or.inl (hxl y ((hmem y).2 ⟨hyr, hall⟩))
              · simp only [not_forall, Bool.not_eq_false] at hall
                obtain ⟨j', hj', hej⟩ := hall
                right
                by_cases hjx : j' = x
                · subst hjx; simpa using hej
                · exact absurd hej (by
                    rw [hy.2 j' ((List.mem_erase_of_ne hjx).2 hj')]; simp)
        · intro y hy
          simp only [List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact hxr
end Topo

theorem topoAdj : TopoAdjStmt := by
  intro k e a rk hrk
  exact (topoAux_inv e a rk hrk k (List.finRange k) (List.nodup_finRange k)
    (by simp)).1

end QREB
