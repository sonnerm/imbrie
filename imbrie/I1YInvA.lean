import imbrie.I1YPhys
import imbrie.SBStart
import imbrie.I1ZDefs
import imbrie.I1YDefs

/-! # I1YInvA · the start with the paper's roster is well formed (stage Y-1, part A)

Round `i1c`, worker Z2. Log `I1Y_log.md` §1. The transfer of `I1ZInvA` to `startY`: the clauses
(J0)–(J9) of `PX.WellFormed` for `startStY`, under `SB.Hyp` and, for (J6) only, **`P2MY`**
(Proposition P2 (M) for the live names; proved in `I1YP2`). The proofs are `I1ZInvA`'s, applied to
the live names: every clause reads a name through its sector (`SB`'s lemmas `lengths`,
`w_ord_floor`, `Prefix.run_diagonal` hold for every sector) and its metadata (the roster's data are
the sector's, `I1YDefs.*_skY`); a live name has positive weight (`ordRTY_pos`, …). (J9) transfers
from `SB.w_j9` through `I1YPhys`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace I1YInvA

open MBL ImbrieModel PX PX.SB I1ZDefs I1YDefs I1YPhys
open Birth.Stage (Numerics)
open ImbrieModel.Prefix.Inventory (Short)

/-! ## The roster's data are those of the actual sectors -/

section Meta
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

theorem ord_metaY (i : OrdIdxR (sOutY P n ω o L)) :
    (ordRT _ i).deg = (ordTermY P n ω o L i).degree ∧
      (ordRT _ i).visit = (ordTermY P n ω o L i).visit := by
  have h := I1ZSkel.sk_eq_iff.mp (ordTermY_sk P n ω o L i)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem pos_metaY (i : PosIdxR (sOutY P n ω o L)) :
    (posRT _ i).deg = (posTermY P n ω o L i).degree ∧
      (posRT _ i).visit = (posTermY P n ω o L i).visit := by
  have h := I1ZSkel.sk_eq_iff.mp (posTermY_sk P n ω o L i)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem pend_metaY (q : PendIdxR (sOrigsY P n ω o L)) :
    (pendRT _ q).deg = (pendTermY P n ω o L q).degree ∧
      (pendRT _ q).visit = (pendTermY P n ω o L q).visit := by
  have h := I1ZSkel.sk_eq_iff.mp (pendTermY_sk P n ω o L q)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem seed_metaY (r : Fin (sOrigsY P n ω o L).length) :
    ((sOrigsY P n ω o L).get r).seed.deg = (seedY P n ω o L r).degree ∧
      ((sOrigsY P n ω o L).get r).seed.visit = (seedY P n ω o L r).visit := by
  have h := I1ZSkel.sk_eq_iff.mp (seedY_sk P n ω o L r)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem ordTermY_short (i : OrdIdxR (sOutY P n ω o L)) : Short (ordTermY P n ω o L i) :=
  (lengths P n ω o L).1 _

theorem posTermY_short (i : PosIdxR (sOutY P n ω o L)) : Short (posTermY P n ω o L i) :=
  (lengths P n ω o L).2.1 _

theorem seedY_short (r : Fin (sOrigsY P n ω o L).length) : Short (seedY P n ω o L r) :=
  (lengths P n ω o L).2.2.1 _

/-- A pending sector's visit contains its origin record's, with the reach inequality (S-4). -/
theorem pend_lengthsY (q : PendIdxR (sOrigsY P n ω o L)) :
    (seedY P n ω o L q.1).visit ≤ (pendTermY P n ω o L q).visit ∧
      (pendTermY P n ω o L q).visit.len + (seedY P n ω o L q.1).degree ≤
        (seedY P n ω o L q.1).visit.len + (pendTermY P n ω o L q).degree :=
  (lengths P n ω o L).2.2.2 _ _

/-! ## Live names have positive weight -/

theorem ordFamR_nonneg (s : I1ZRoster.RState L) (hs : I1YRoster.SNN s) :
    I1YRoster.FNN (ordFamR s) := by
  rintro (i | i)
  · exact hs.2.1 _ (List.get_mem _ _)
  · exact I1YRoster.rTailFam_nonneg hs.2.2 i

theorem ordRTY_pos (μ : ℤ → Bool) (i : OrdIdxY (yOut P μ o L)) : 0 < (ordRT _ i.1).wt :=
  lt_of_le_of_ne (ordFamR_nonneg L _ (I1YRoster.yRun_nonneg _ μ o _) i.1.1) (Ne.symm i.2)

theorem posRTY_pos (μ : ℤ → Bool) (i : PosIdxY (yOut P μ o L)) : 0 < (posRT _ i.1).wt :=
  lt_of_le_of_ne ((I1YRoster.yRun_nonneg (L := L) (K P) μ o (K P)).1 _ (List.get_mem _ _))
    (Ne.symm i.2)

theorem pendRTY_pos (μ : ℤ → Bool) (q : PendIdxY (yOrigs P μ o L)) : 0 < (pendRT _ q.1).wt :=
  lt_of_le_of_ne ((I1YRoster.yPrun_nonneg (L := L) (K P) μ o (K P) _ (List.get_mem _ _)).2 q.1.2.1)
    (Ne.symm q.2)

end Meta

/-! ## Proposition P2 (M) for the live names: the hypothesis of (J6) -/

/-- **Proposition P2 (M)** (`i1z_leftovers.md` §2) for the live names of `startY`: every live
prefix sector has norm `≤ α Γ^p`, `α` its syntactic weight, `p` its degree. Proved in `I1YP2` on the
unit box for cutoffs with `0 ≤ χ ≤ 1`. -/
structure P2MY (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) : Prop where
  ord : ∀ i : OrdIdxY (sOutY P n ω o L),
    ‖(ordTermY P n ω o L i.1).value‖ ≤ P.M ((ordRT _ i.1).wt : ℝ) (ordRT _ i.1).deg
  pos : ∀ i : PosIdxY (sOutY P n ω o L),
    ‖(posTermY P n ω o L i.1).value‖ ≤ P.M ((posRT _ i.1).wt : ℝ) (posRT _ i.1).deg
  pend : ∀ q : PendIdxY (sOrigsY P n ω o L),
    ‖(pendTermY P n ω o L q.1).value‖ ≤ P.M ((pendRT _ q.1).wt : ℝ) (pendRT _ q.1).deg

/-! ## The clauses -/

section W
variable {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder} {o : ℤ}
  {L : ℕ} {plus : Config L}

theorem y_j0 : J0 ω o (startStY P n ω o L plus) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Prefix.regular_hermitian _, ?_, ?_⟩
    · show 1 ≤ (ordRT _ i.1).deg
      rw [(ord_metaY P n ω o L i.1).1]; exact (ordTermY P n ω o L i.1).positive
    · show (0 : ℝ) < ((ordRT _ i.1).wt : ℝ)
      exact Rat.cast_pos.mpr (ordRTY_pos P o L _ i)
  · intro q
    refine ⟨Prefix.regular_hermitian _, ?_, ?_, subset_rfl⟩
    · show 1 ≤ (pendRT _ q.1).deg
      rw [(pend_metaY P n ω o L q.1).1]; exact (pendTermY P n ω o L q.1).positive
    · show (0 : ℝ) < ((pendRT _ q.1).wt : ℝ)
      exact Rat.cast_pos.mpr (pendRTY_pos P o L _ q)
  · intro j
    rcases j with b | i
    · exact bareTerm_isHermitian ω o b
    · exact Prefix.regular_hermitian _
  · intro j src hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      exact ⟨rfl, rfl⟩
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      refine ⟨?_, ?_⟩
      · rw [(pos_metaY P n ω o L i.1).1]; exact (posTermY P n ω o L i.1).positive
      · exact Rat.cast_pos.mpr (posRTY_pos P o L _ i)

theorem y_j1 : J1 (startStY P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro c j _ Q
    exact Commute.one_right _
  · intro (c : Fin L) _
    refine ⟨?_, rfl⟩
    exact card_cell_single c

theorem y_j2 : J2 (startStY P n ω o L plus) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hm := sbhp_buf_nonempty _ (rlo_val _ i.1.2)
    refine ⟨?_, ?_, w_booking_buf _ _ hm⟩
    · show MFI.SupportedOn ((Partition.single L).phys (buf (ordRT _ i.1).visit))
        (ordTermY P n ω o L i.1).value
      rw [(ord_metaY P n ω o L i.1).2]; exact w_support_buf _
    · show rlo _ i.1.2 ∈ (Partition.single L).phys (buf (ordRT _ i.1).visit)
      rw [phys_single]; exact hm
  · intro q
    have hle := pend_lengthsY P n ω o L q.1
    have hm0 := sbhp_buf_nonempty _ (rlo_val _ q.1.2.2)
    have hm : rlo _ q.1.2.2 ∈ (buf (pendRT _ q.1).visit : Finset (Fin L)) := by
      rw [(pend_metaY P n ω o L q.1).2]
      rw [(seed_metaY P n ω o L q.1.1).2] at hm0
      exact sbhp_buf_mono hle.1 hm0
    have hb := w_booking_buf _ _ hm
    refine ⟨?_, ?_, hb, hb⟩
    · show MFI.SupportedOn ((Partition.single L).phys (buf (pendRT _ q.1).visit))
        (pendTermY P n ω o L q.1).value
      rw [(pend_metaY P n ω o L q.1).2]; exact w_support_buf _
    · show rlo _ q.1.2.2 ∈ (Partition.single L).phys (buf (pendRT _ q.1).visit)
      rw [phys_single]; exact hm
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      have hm := sbhp_buf_nonempty _ (rlo_val _ i.1.2)
      refine ⟨?_, ?_, w_booking_buf _ _ hm, hm, ?_⟩
      · show MFI.SupportedOn ((Partition.single L).phys (buf (posRT _ i.1).visit))
          (posTermY P n ω o L i.1).value
        rw [(pos_metaY P n ω o L i.1).2]; exact w_support_buf _
      · show rlo _ i.1.2 ∈ (Partition.single L).phys (buf (posRT _ i.1).visit)
        rw [phys_single]; exact hm
      · intro (c : Fin (Partition.single L).n) hc
        refine ⟨(c : Fin L), ?_⟩
        show (c : Fin L) ∈ (Partition.single L).cell c ∩ buf (posRT _ i.1).visit
        rw [Partition.single_cell]
        exact Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, hc⟩

theorem y_j3 (h : Hyp P par n C ω) : J3 P (startStY P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro i
    show (buf (ordRT _ i.1).visit).card ≤ P.s * (ordRT _ i.1).deg
    rw [(ord_metaY P n ω o L i.1).1, (ord_metaY P n ω o L i.1).2]
    exact w_card_buf_le P h.valid _ (ordTermY_short P n ω o L i.1)
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      show (buf (posRT _ i.1).visit).card ≤ P.s * (posRT _ i.1).deg
      rw [(pos_metaY P n ω o L i.1).1, (pos_metaY P n ω o L i.1).2]
      exact w_card_buf_le P h.valid _ (posTermY_short P n ω o L i.1)

theorem y_j4 (h : Hyp P par n C ω) : J4 P (startStY P n ω o L plus) := by
  have h1 : 2 ≤ P.a 1 := by
    have := h.valid.a_mono (show 0 < 1 by norm_num)
    have := h.valid.one_le_a0
    omega
  refine ⟨?_, ?_⟩
  · intro i
    have := w_ord_floor P n ω o L ((ordIsoY P n ω o L).e.symm i.1.1)
    show P.a 1 ≤ (ordRT _ i.1).deg
    rw [(ord_metaY P n ω o L i.1).1]
    have hd : P.a 1 - 1 < (ordTermY P n ω o L i.1).degree := this
    omega
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      have := (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _
        (Fin.cast (outRelY P n ω o L).diag.length.symm i.1.1))).2
      show (posRT _ i.1).deg < P.a 1
      rw [(pos_metaY P n ω o L i.1).1]
      have hd : (posTermY P n ω o L i.1).degree ≤ P.a 1 - 1 := this
      omega

theorem y_j5 : J5 (startStY P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro j src i hj hn
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys (buf (ordRT _ i.1).visit) := hn
      rw [phys_single, (ord_metaY P n ω o L i.1).2] at hn'
      exact w_commute_bare src (ordTermY P n ω o L i.1) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj
  · intro j src q hj hn
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys (buf (pendRT _ q.1).visit) := hn
      rw [phys_single, (pend_metaY P n ω o L q.1).2] at hn'
      exact w_commute_bare src (pendTermY P n ω o L q.1) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj

/-- **(J6) from Proposition P2 (M).** -/
theorem y_j6 (h2 : P2MY P n ω o L) : J6 P (startStY P n ω o L plus) := by
  refine ⟨fun i => h2.ord i, fun q => h2.pend q, ?_, ?_⟩
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact h2.pos i
  · intro j K ρ hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj
      cases hj

theorem y_j7 (h : Hyp P par n C ω) : J7 P (startStY P n ω o L plus) := by
  intro j p x α I0 hj
  rcases j with b | i
  · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
    cases hj
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
    cases hj
    have hs := posTermY_short P n ω o L i.1
    have h1 := w_card_buf (L := L) (posTermY P n ω o L i.1).visit
    have h2 : 1 ≤ (posTermY P n ω o L i.1).visit.len := by unfold Birth.Geometry.Ival.len; omega
    have h5 := h.valid.Cph
    change ((buf (L := L) (posRT _ i.1).visit).card : ℝ) ≤ P.Cph * ((posRT _ i.1).deg : ℝ)
    rw [(pos_metaY P n ω o L i.1).1, (pos_metaY P n ω o L i.1).2]
    have hs' : (posTermY P n ω o L i.1).visit.len ≤ (posTermY P n ω o L i.1).degree := hs
    have : (buf (L := L) (posTermY P n ω o L i.1).visit).card ≤
        3 * (posTermY P n ω o L i.1).degree := by omega
    have h6 : ((buf (L := L) (posTermY P n ω o L i.1).visit).card : ℝ) ≤
        3 * ((posTermY P n ω o L i.1).degree : ℝ) := by exact_mod_cast this
    have h7 : (0:ℝ) ≤ ((posTermY P n ω o L i.1).degree : ℝ) := Nat.cast_nonneg _
    exact h6.trans (mul_le_mul_of_nonneg_right h5 h7)

theorem y_j8 (h : Hyp P par n C ω) : J8 P (startStY P n ω o L plus) := by
  have hno : ∀ j : (startStY P n ω o L plus).aIdx,
      ¬ ((startStY P n ω o L plus).atom j).IsTable := by
    intro j ⟨K, ρ, hj⟩
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj
      cases hj
  refine ⟨?_, ?_⟩
  · intro j K ρ hj
    exact absurd ⟨K, ρ, hj⟩ (hno j)
  · intro c
    rw [Finset.sum_eq_zero]
    · exact mul_nonneg h.valid.Cref (Nat.cast_nonneg _)
    · intro j hj
      exact absurd (Finset.mem_filter.1 hj).2.1 (hno j)

/-- **(J9) transfers from `SB.start`** (`I1YPhys`). -/
theorem y_j9 (h : Hyp P par n C ω) : J9 P ω o (startStY P n ω o L plus) := by
  have hJ := w_j9 (P := P) (n := n) (ω := ω) (o := o) (L := L) (plus := plus) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with b | i
    · exact bareTerm_isDiag ω o b
    · exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)).1
  · exact (summable_ordY_iff P n ω o L plus).2 hJ.sum_ord
  · exact (summable_pendY_iff P n ω o L plus).2 hJ.sum_pend
  · exact (replay_iffY P n ω o L plus _).2 hJ.replay

end W

end I1YInvA
