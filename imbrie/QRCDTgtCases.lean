import imbrie.QRCLS1Exact
import imbrie.I1Geom
import imbrie.PPA2
import imbrie.PPDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT2CatDef
import imbrie.QRCDTgt
import imbrie.QRFreeDown

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX PX.RS QPRun QPT1Def QPT1Price QPRLT1 QPT2Cat

variable {L : ℕ}

namespace Tgt

/-! ## 2. Guard cover by the formal register -/

section LocCov
open I1Geom PP

theorem fold_sub (par : RegParams) : ∀ (t : List BirthRec) (R : Reg) (d : PP.Iv), d ∈ R.cells →
    ∃ d' ∈ (t.foldl (commitRec par) R).cells, d.Sub d' := by
  intro t
  induction t with
  | nil => intro R d h; exact ⟨d, h, ⟨le_rfl, le_rfl⟩⟩
  | cons x t ih =>
    intro R d h
    rw [List.foldl_cons]
    by_cases hs : d.Sub x.S
    · obtain ⟨d', hd', hsub⟩ := ih (commitRec par R x) x.S (by
        rw [commitRec_cells]; exact List.mem_append_right _ (List.mem_singleton_self _))
      exact ⟨d', hd', PP.A2.sub_trans hs hsub⟩
    · refine ih _ d ?_
      rw [commitRec_cells]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨h, ?_⟩)
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hs

theorem fold_cover (par : RegParams) : ∀ (t : List BirthRec) (R : Reg), ∀ β ∈ t,
    ∃ d ∈ (t.foldl (commitRec par) R).cells, β.S.Sub d := by
  intro t
  induction t with
  | nil => intro R β h; exact absurd h List.not_mem_nil
  | cons x t ih =>
    intro R β hβ
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hβ with rfl | h
    · exact fold_sub par t _ β.S (by
        rw [commitRec_cells]; exact List.mem_append_right _ (List.mem_singleton_self _))
    · exact ih _ β h

/-- A record of a clock `< n` has its guard inside a stored cell of the formal register of clock `n`. -/
theorem fReg_cover (par : RegParams) {H : List BirthRec} {n : ℕ} {β : BirthRec} (hβ : β ∈ H) (hk : β.k < n) :
    ∃ d ∈ (fReg par H n).cells, β.S.Sub d :=
  fold_cover par _ reg0 β (List.mem_filter.2 ⟨hβ, by simpa using hk⟩)

end LocCov


/-! ## 3. The run invariant from the three operations -/

theorem cutRun_of_ops {s : Side} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (h0 : CutStartStmt s F par' γ) (hp : CutPassStmt s F par' γ) (hst : CutStepStmt s F par' γ) :
    CutRunStmt s F par' γ := by
  intro C θ0 β' K hL L e r ω μ H j hW hsc hpc t
  induction t with
  | zero =>
    intro hfree
    have hy := h0 hL L e r ω μ H j hW hsc hpc
    exact ⟨hy, hp hL L e r ω μ H j hW hsc hpc 0 hy (hfree 0 le_rfl)⟩
  | succ t ih =>
    intro hfree
    obtain ⟨hy, hw⟩ := ih (fun k hk => hfree k (by omega))
    have hy' := hst hL L e r ω μ H j hW hsc hpc t hw (hfree t (by omega)) (hfree (t + 1) le_rfl)
    exact ⟨hy', hp hL L e r ω μ H j hW hsc hpc (t + 1) hy' (hfree (t + 1) le_rfl)⟩


/-! ## 4. No link at a cut state -/

section NotLink
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist}

/-- A free site of the witness run shares its cell with no other site. -/
theorem free_cell_eq {e : CD.Key} {r : RowKey} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ)
    {x y : Fin L} (hx : FreeAt (WRun F par' γ L ω μ H t) x)
    (hxy : (WRun F par' γ L ω μ H t).st.part.cellOf x = (WRun F par' γ L ω μ H t).st.part.cellOf y) : y = x := by
  cases t with
  | zero =>
    have h1 : (Partition.single L).cellOf x = (Partition.single L).cellOf y := hxy
    have hx' := (Partition.single L).mem_cellOf x
    have hy' := (Partition.single L).mem_cellOf y
    rw [← h1] at hy'
    rw [Partition.single_cell] at hx' hy'
    have e1 : x = (((Partition.single L).cellOf x : Fin (Partition.single L).n) : Fin L) := Finset.mem_singleton.1 hx'
    have e2 : y = (((Partition.single L).cellOf x : Fin (Partition.single L).n) : Fin L) := Finset.mem_singleton.1 hy'
    exact e2.trans e1.symm
  | succ t0 =>
    have hF := (FD.freeAt_wRun_succ hW t0 x).1 hx
    have hdis := QRCLS1.cells_disj hW (t0 + 1)
    set R := (runT F par' γ L ω μ H (t0 + 1)).F with hR
    have hxy' : (partOf L R.cells).cellOf x = (partOf L R.cells).cellOf y := hxy
    have hbx := (partOf L R.cells).mem_cellOf x
    have hyx : y ∈ (partOf L R.cells).cell ((partOf L R.cells).cellOf x) := by
      rw [hxy']; exact (partOf L R.cells).mem_cellOf y
    rcases QRCLS1.ex_site_cases hdis hbx hyx with h | ⟨d, hd, hxd, -⟩
    · exact h
    · exact absurd ⟨d, hd, hxd⟩ hF

theorem notLinkCut {s : Side} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} : NotLinkCutStmt s F par' γ := by
  intro L e r ω μ H j hW hpc t hinv hcf
  constructor
  · rintro ⟨a, hnt, ⟨z, hz, hzd⟩, w, hw, hwd⟩
    rcases hinv.nt a hnt with h | h
    · have := h w hw; omega
    · have := h z hz; omega
  · rintro ⟨x, y, hx, hy, hxy⟩
    have hyx := free_cell_eq hW t (hcf x hx) hxy
    have hd : dS s e (x.val : ℤ) = 0 := by rw [hx]; exact dS_col s e
    rw [hyx] at hy
    omega

end NotLink


/-! ## 5. The soft-pad exclusion -/

theorem softPadColVoid_of {s : Side} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (h : CutRunStmt s F par' γ) : SoftPadColVoidStmt s F par' γ := by
  intro C θ0 β' K hL L e r ω μ H j hW hsc hpc t hfree hlink
  have hinv := (h hL L e r ω μ H j hW hsc hpc t hfree).2
  have hn := notLinkCut (s := s) (F := F) (par' := par') (γ := γ) L e r ω μ H j hW hpc t hinv (hfree t le_rfl)
  rcases hlink with h1 | h1
  · exact hn.1 h1
  · exact hn.2 h1


/-! ## 6. Small lemmas -/

theorem fin_of_int {n : ℤ} (h0 : 0 ≤ n) (h1 : n < L) : ∃ z : Fin L, (z.val : ℤ) = n :=
  ⟨⟨n.toNat, by omega⟩, by simp only; omega⟩

theorem domSet_mono {s : Side} {e : CD.Key} {W W' : Finset (Fin L)} (h : W ⊆ W') :
    DomSet s e W ⊆ DomSet s e W' := by
  intro z hz
  simp only [DomSet, Finset.mem_filter] at hz ⊢
  obtain ⟨h1, h2, w, hw, hd⟩ := hz
  exact ⟨h1, h2, w, h hw, hd⟩

end Tgt
end QRCSD
