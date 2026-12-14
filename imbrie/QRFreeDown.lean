import imbrie.I1Geom
import imbrie.PPDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRCLS1
import imbrie.QRCSDStmt

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX.RS QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

namespace FD

example (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) :
    ∀ x, FreeAt (WRun F par' γ L ω μ H 0) x := by
  intro x
  unfold FreeAt
  rfl

/-- stored-cell coverage -/
def Cov (L : ℕ) (cells : List PP.Iv) (x : Fin L) : Prop := ∃ d ∈ cells, x ∈ clip L d

theorem flag_false_iff (cells : List PP.Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (x : Fin L) :
    flagOf L cells (partOf L cells) ((partOf L cells).cellOf x) = false ↔ ¬ Cov L cells x := by
  rcases partOf_cases L cells hd ((partOf L cells).cellOf x) with ⟨h1, d, hd', hc⟩ | ⟨h1, i, hc, hi⟩
  · have hx := (partOf L cells).mem_cellOf x
    rw [hc] at hx
    simp only [h1, Bool.true_eq_false, false_iff, not_not]
    exact ⟨d, hd', hx⟩
  · have hx := (partOf L cells).mem_cellOf x
    rw [hc, Finset.mem_singleton] at hx
    subst hx
    simp only [h1, true_iff]
    rintro ⟨d, hd', hh⟩
    exact hi d hd' hh

/-! ## The witness run -/

section W
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist}

/-- **Bridge (witness).** At clock `k + 1`, freeness is "in no stored cell of the register". Needs the stored
cells pairwise disjoint (`QRCLS1.cells_disj`, from `RowWit`). -/
theorem freeAt_wRun_succ {e : CD.Key} {r : RowKey} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (x : Fin L) : FreeAt (WRun F par' γ L ω μ H (k + 1)) x ↔ ¬ Cov L (runT F par' γ L ω μ H (k + 1)).F.cells x :=
  flag_false_iff _ (QRCLS1.cells_disj hW (k + 1)) x

end W

/-! ## Stored cells are guards of births -/

section Guards
open I1Geom PP

theorem mem_fold_cells (par : RegParams) : ∀ (t : List BirthRec) (R : Reg) (d : PP.Iv),
    d ∈ (t.foldl (commitRec par) R).cells → d ∈ R.cells ∨ ∃ β ∈ t, d = β.S := by
  intro t
  induction t with
  | nil => intro R d h; exact Or.inl h
  | cons x t ih =>
    intro R d h
    rw [List.foldl_cons] at h
    rcases ih _ d h with h1 | ⟨β, hβ, hd⟩
    · rw [commitRec_cells, List.mem_append, List.mem_filter, List.mem_singleton] at h1
      rcases h1 with ⟨h3, _⟩ | h3
      · exact Or.inl h3
      · exact Or.inr ⟨x, List.mem_cons_self, h3⟩
    · exact Or.inr ⟨β, List.mem_cons_of_mem _ hβ, hd⟩

/-- **A stored cell of the formal register of clock `k` is the guard `S` of a record of a clock `< k`.** -/
theorem mem_fReg_cells {par : RegParams} {H : List BirthRec} {k : ℕ} {d : PP.Iv}
    (h : d ∈ (fReg par H k).cells) : ∃ β ∈ H, β.k < k ∧ d = β.S := by
  rcases mem_fold_cells par _ reg0 d h with h1 | ⟨β, hβ, hd⟩
  · exact absurd h1 List.not_mem_nil
  · rw [List.mem_filter] at hβ
    exact ⟨β, hβ.1, by simpa using hβ.2, hd⟩

end Guards

end FD
end QRCSD
