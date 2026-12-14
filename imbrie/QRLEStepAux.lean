import imbrie.QRLE
import imbrie.QUO2aRun
import imbrie.I1OpStep

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW QUO2aRun

namespace QRLE
open I1OpStep

variable {L : ℕ}


/-! ## 1. Products of gates over matching cells -/

section Cells
variable {G : Type*} [Monoid G]

theorem cell_eq_idx (P : Partition L) {c d : Fin P.n} (h : P.cell c = P.cell d) : c = d := by
  by_contra hne
  obtain ⟨z, hz⟩ := P.cell_nonempty c
  have hd := P.cell_disjoint hne
  rw [← h] at hd
  exact Finset.disjoint_left.1 hd hz hz

theorem cut_lt_L (P : Partition L) (j : Fin P.n) : P.cut j.castSucc < L := by
  have h1 : P.cut j.castSucc < P.cut j.succ := P.mono Fin.castSucc_lt_succ
  have h2 : P.cut j.succ ≤ P.cut (Fin.last P.n) := P.mono.monotone (Fin.le_last _)
  rw [P.last] at h2
  omega

theorem cut_eq_of_cell_eq {P1 P2 : Partition L} {c : Fin P1.n} {d : Fin P2.n}
    (h : P1.cell c = P2.cell d) : P1.cut c.castSucc = P2.cut d.castSucc := by
  have h1 : (⟨P1.cut c.castSucc, cut_lt_L P1 c⟩ : Fin L) ∈ P2.cell d := by
    rw [← h, Partition.mem_cell]
    exact ⟨le_refl _, P1.mono Fin.castSucc_lt_succ⟩
  have h2 : (⟨P2.cut d.castSucc, cut_lt_L P2 d⟩ : Fin L) ∈ P1.cell c := by
    rw [h, Partition.mem_cell]
    exact ⟨le_refl _, P2.mono Fin.castSucc_lt_succ⟩
  rw [Partition.mem_cell] at h1 h2
  have := h1.1
  have := h2.1
  simp only at *
  omega

/-- **Products of gates over matching cells inside `C`**, in cell order. -/
theorem prod_gates_eq (P1 P2 : Partition L) (g1 : Fin P1.n → G) (g2 : Fin P2.n → G)
    (C : Finset (Fin L))
    (h12 : ∀ c, P1.cell c ⊆ C → ∃ d, P2.cell d = P1.cell c ∧ g2 d = g1 c)
    (h21 : ∀ d, P2.cell d ⊆ C → ∃ c, P1.cell c = P2.cell d) :
    ((((List.finRange P1.n).filter fun c => P1.cell c ⊆ C).map g1).prod) =
      ((((List.finRange P2.n).filter fun d => P2.cell d ⊆ C).map g2).prod) := by
  set l1 := (List.finRange P1.n).filter fun c => P1.cell c ⊆ C with hl1
  set l2 := (List.finRange P2.n).filter fun d => P2.cell d ⊆ C with hl2
  set k1 : Fin P1.n → ℕ := fun c => P1.cut c.castSucc with hk1
  set k2 : Fin P2.n → ℕ := fun c => P2.cut c.castSucc with hk2
  have mono1 : StrictMono k1 := P1.mono.comp Fin.strictMono_castSucc
  have mono2 : StrictMono k2 := P2.mono.comp Fin.strictMono_castSucc
  have s1 : (l1.map k1).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun a b h => mono1 h) ((List.pairwise_lt_finRange P1.n).filter _)
  have s2 : (l2.map k2).Pairwise (· < ·) :=
    List.Pairwise.map _ (fun a b h => mono2 h) ((List.pairwise_lt_finRange P2.n).filter _)
  have hmem : ∀ x, x ∈ l1.map k1 ↔ x ∈ l2.map k2 := by
    intro x
    simp only [List.mem_map, hl1, hl2, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd, _⟩ := h12 c hc
      exact ⟨d, hd ▸ hc, (cut_eq_of_cell_eq hd)⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨c, hc⟩ := h21 d hd
      exact ⟨c, hc ▸ hd, cut_eq_of_cell_eq hc⟩
  have hk : l1.map k1 = l2.map k2 :=
    List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (s1.imp le_of_lt) (s2.imp le_of_lt)
      ((List.perm_ext_iff_of_nodup (s1.imp ne_of_lt) (s2.imp ne_of_lt)).2 hmem)
  let Gf : ℕ → G := fun k => if h : ∃ c ∈ l1, k1 c = k then g1 h.choose else 1
  have e1 : ∀ c ∈ l1, Gf (k1 c) = g1 c := by
    intro c hc
    have h : ∃ c' ∈ l1, k1 c' = k1 c := ⟨c, hc, rfl⟩
    simp only [Gf, h, ↓reduceDIte]
    rw [mono1.injective h.choose_spec.2]
  have e2 : ∀ d ∈ l2, Gf (k2 d) = g2 d := by
    intro d hd
    have hd' : P2.cell d ⊆ C := by simpa [hl2] using hd
    obtain ⟨c, hc⟩ := h21 d hd'
    have hc1 : c ∈ l1 := by simp [hl1, hc, hd']
    obtain ⟨d', hd'1, hd'2⟩ := h12 c (hc ▸ hd')
    have hdd : d' = d := cell_eq_idx P2 (hd'1.trans hc)
    subst hdd
    have hkk : k2 d' = k1 c := (cut_eq_of_cell_eq hc).symm
    rw [hd'2, hkk, e1 c hc1]
  have hmap : l1.map g1 = l2.map g2 := by
    rw [List.map_congr_left (fun c hc => (e1 c hc).symm), List.map_congr_left (fun d hd => (e2 d hd).symm)]
    show List.map (Gf ∘ k1) l1 = List.map (Gf ∘ k2) l2
    rw [← List.map_map, ← List.map_map, hk]
  rw [hmap]

end Cells

/-! ## 2. The cell gates of a step output -/

/-- The product, in cell order, of the gates of the cells of `Y` contained in `C` (`oldGates`). -/
def gatesIn (Y : GState L) (C : Finset (Fin L)) : unitaryGroup (Config L) ℂ :=
  ((((List.finRange Y.st.part.n).filter fun c => Y.st.part.cell c ⊆ C).map Y.st.gate).prod)

theorem gatesIn_eq {Kv C : Finset (Fin L)} {Y Y' : GState L} (h : LocY Kv Y Y') (hC : C ⊆ Kv) :
    gatesIn Y' C = gatesIn Y C := by
  obtain ⟨⟨e, _⟩, hg⟩ := h
  refine (prod_gates_eq Y.st.part Y'.st.part Y.st.gate Y'.st.gate C ?_ ?_).symm
  · intro c hc
    obtain ⟨d, hd, _⟩ := (e.cells _ (hc.trans hC) (Y.st.isPart c)).1 ⟨c, rfl, rfl⟩
    exact ⟨d, hd, hg c d (hc.trans hC) hd⟩
  · intro d hd
    obtain ⟨c, hc, _⟩ := (e.cells _ (hd.trans hC) (Y'.st.isPart d)).2 ⟨d, rfl, rfl⟩
    exact ⟨c, hc⟩

theorem oldGates_eq {Kv C : Finset (Fin L)} {Y Y' : GState L} (h : LocY Kv Y Y') (hC : C ⊆ Kv)
    (s : PX.StrongData Y.inter) (s' : PX.StrongData Y'.inter) (c' : Fin s.part.n) (c'' : Fin s'.part.n)
    (hc : s'.part.cell c'' = s.part.cell c') (hcC : s.part.cell c' = C) :
    s'.oldGates c'' = s.oldGates c' := by
  have := gatesIn_eq h hC
  unfold gatesIn at this
  show gatesIn Y' (s'.part.cell c'') = gatesIn Y (s.part.cell c')
  rw [hc, hcC] at *
  exact this

/-- **The cell gates of the new cells inside `K`** agree when the rotations of the births of those cells do. -/
theorem cellGt_opStepT {P P' : PX.Params} {c : PP.StepCfg} {Z Z' : GState L} {F : PP.Reg} {bs : List Trip}
    {t t' : Fin bs.length → unitaryGroup (Config L) ℂ} {m m' : Fin bs.length → Bool}
    {K Kv : Finset (Fin L)} (hK : K ⊆ Kv) (h : LocY Kv Z Z')
    (hrot : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) ⊆ K →
      t τ.1 = t' τ.1) :
    CellGt K (opStepT P c Z F bs t m).1 (opStepT P' c Z' F bs t' m').1 := by
  intro c0 c1 hc0 hc1
  have h01 : c1 = c0 := cell_eq_idx _ hc1
  subst h01
  have hT : (stepDataT P' Z' (cc (commitBs c F bs)) bs t').T c1 =
      (stepDataT P Z (cc (commitBs c F bs)) bs t).T c1 := by
    dsimp only [stepDataT, stepStrongT]
    by_cases hex : ∃ τ : TIx L bs, sCell (cc (commitBs c F bs)) bs τ = c1
    · simp only [hex, ↓reduceDIte]
      refine (hrot _ ?_).symm
      rw [Classical.choose_spec hex]
      exact hc0
    · simp only [hex, ↓reduceDIte]
  show (stepDataT P' Z' (cc (commitBs c F bs)) bs t').T c1 *
      (stepDataT P' Z' (cc (commitBs c F bs)) bs t').oldGates c1 =
    (stepDataT P Z (cc (commitBs c F bs)) bs t).T c1 *
      (stepDataT P Z (cc (commitBs c F bs)) bs t).oldGates c1
  rw [hT, oldGates_eq h (C := (stepDataT P Z (cc (commitBs c F bs)) bs t).part.cell c1) (hc0.trans hK)
    (stepDataT P Z (cc (commitBs c F bs)) bs t).toStrongData
    (stepDataT P' Z' (cc (commitBs c F bs)) bs t').toStrongData c1 c1 hc1 rfl]

