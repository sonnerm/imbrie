import imbrie.I1YInvA
import imbrie.I1ZDefs
import imbrie.I1YDefs

/-! # I1YInvB · the start invariant of the start with the paper's roster (stage Y-1, part B)

Round `i1c`, worker Z2. Log `I1Y_log.md` §1. The transfer of `I1ZInvB` to `startY`.

**`startY_inv`**: `RP.StartInv P ω o par (startY …) (SB.startReg …)` under
* `SB.Hyp P par n C ω` (unchanged);
* `I1YInvA.P2MY` (P2 (M) for the live names; (J6) only; proved in `I1YP2`);
* `InvRY` (the inventory (P1′) of the **paper's roster**, live names only, at `D_{−1} := Dprev 1`:
  (J10), (J10G) only; a statement about `P` and the mask). It is weaker than `I1ZInvB.InvR` (fewer
  names), and it is still **not** implied by `SB.Hyp` (`I1YJ10.j10_failsY`).

Every other clause holds as for `startZ`: `GHist`, `PendWF` (P2, P3, `RegBound` for every live origin;
(O), (W) from the register, which is `SB.start`'s; (Of); (Z) from `SB.sbhp_prun_zero`), graded
finiteness, and `RInv` ((OCoh) by reindexing to `SB.start`'s origins). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1YInvB

open MBL ImbrieModel PX PX.PW PX.RS PX.SB I1ZDefs I1YDefs I1YInvA
open Birth.Stage (Numerics)

/-! ## The inventory of the paper's roster -/

/-- **The inventory (P1′) of the paper's roster**, at `D_{−1} := Dprev 1` (`rule_spec.md` 1.3.3
(P1′), 1.3.5 (J10)): the clauses of (J10), (J10G) at PX clock 1 for the live names. A statement
about `P` and the mask only. -/
structure InvRY (P : Params) {L : ℕ} (s : I1ZRoster.RState L) (os : List (I1ZRoster.ROrig L)) : Prop where
  ord : ∀ (y : Fin L) (p : ℕ) (t : Finset (OrdIdxY s)),
    (∀ i ∈ t, rlo _ i.1.2 = y ∧ (ordRT s i.1).deg = p) →
      ∑ i ∈ t, ((ordRT s i.1).wt : ℝ) ≤ P.Dprev 1 ^ p
  Npos : ∀ y p, ∑ j, (kindY s j).posW y p ≤ P.Dprev 1 ^ p
  Nres : ∀ y p, ∑' q : PendIdxY os, (precR os 0 q.1).resW y p ≤
    P.Cres * (1 + p) ^ 5 * P.Dprev 1 ^ p
  ordw : ∀ (y : Fin L) (p : ℕ) (t : Finset (OrdIdxY s)) (u : Finset (PendIdxY os)),
    (∀ i ∈ t, rlo _ i.1.2 = y ∧ (ordRT s i.1).deg = p) →
    (∀ q ∈ u, rlo _ q.1.2.2 = y ∧ (pendRT os q.1).deg = p ∧ (os.get q.1.1).seed.deg < p) →
      ∑ i ∈ t, ((ordRT s i.1).wt : ℝ) + ∑ q ∈ u, ((pendRT os q.1).wt : ℝ) ≤ P.Dprev 1 ^ p
  resHi : ∀ y p, P.a 1 ≤ p → ∑' q : PendIdxY os, (precR os 0 q.1).resW y p ≤ P.Dprev 1 ^ p

section Clauses
variable {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder} {o : ℤ}
  {L : ℕ} {plus : Config L}

theorem y_j10 (hI : InvRY P (sOutY P n ω o L) (sOrigsY P n ω o L)) :
    J10 P (startStY P n ω o L plus) :=
  ⟨hI.ord, hI.Npos, hI.Nres⟩

theorem y_j10g (hI : InvRY P (sOutY P n ω o L) (sOrigsY P n ω o L)) :
    J10G P (startY P n ω o L par plus) :=
  ⟨y_j10 hI, hI.ordw, hI.resHi⟩

/-! ## `GHist` and graded finiteness -/

theorem y_ghist : GHist P ω o (startStY P n ω o L plus) := by
  refine ⟨fun p => ?_, fun j p x α I0 hj => ?_, ?_⟩
  · let g : PendIdxY (sOrigsY P n ω o L) → Σ r : Fin (origs P n ω o L).length,
        ((origs P n ω o L).get r).fam.idx := fun q =>
      ⟨origIdxY P n ω o L q.1.1, ((origOLY P n ω o L).get (origIdxY P n ω o L q.1.1)).e.symm q.1.2.1⟩
    have hg : Function.Injective g := by
      rintro ⟨⟨r, i, hi⟩, hl⟩ ⟨⟨r', i', hi'⟩, hl'⟩ he
      have h1 : r = r' := Fin.ext (congrArg (fun x => x.1.val) he)
      subst h1
      have h2 := eq_of_heq (Sigma.ext_iff.mp he).2
      have h3 := ((origOLY P n ω o L).get (origIdxY P n ω o L r)).e.symm.injective h2
      subst h3
      rfl
    have hB : Set.Finite {x : Σ r : Fin (origs P n ω o L).length,
        ((origs P n ω o L).get r).fam.idx | (((origs P n ω o L).get x.1).fam.term x.2).degree = p} := by
      have : {x : Σ r : Fin (origs P n ω o L).length, ((origs P n ω o L).get r).fam.idx |
          (((origs P n ω o L).get x.1).fam.term x.2).degree = p} ⊆
          ⋃ r : Fin (origs P n ω o L).length, Sigma.mk r ''
            {i | (((origs P n ω o L).get r).fam.term i).degree = p} := by
        rintro ⟨r, i⟩ hx
        exact Set.mem_iUnion.2 ⟨r, ⟨i, hx, rfl⟩⟩
      refine Set.Finite.subset ?_ this
      exact Set.finite_iUnion (fun r => (sbhp_fd_prun P.χ n (K P) (mask n ω) P.γ ω o L (K P) _
        (List.get_mem _ _) p).image _)
    refine (hB.preimage hg.injOn).subset ?_
    intro q hq
    have hq' : (pendRT _ q.1).deg = p := hq
    rw [(pend_metaY P n ω o L q.1).1] at hq'
    exact hq'
  · rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact sbhp_buf_interval _
  · refine ⟨⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim⟩, ?_⟩
    constructor
    · intro r; exact r.elim
    · intro j K ρ hj
      rcases j with b | i
      · change AtomKind.bare b = AtomKind.table K ρ at hj; cases hj
      · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj; cases hj
    · intro r; exact r.elim
    · intro r; exact r.elim
    · intro j j' src hj hj'
      rcases j with b | i <;> rcases j' with b' | i'
      · change AtomKind.bare b = AtomKind.bare src at hj
        change AtomKind.bare b' = AtomKind.bare src at hj'
        cases hj; cases hj'; rfl
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj'; cases hj'
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj; cases hj
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj; cases hj
    · intro j r; exact r.elim
    · intro r; exact r.elim
    · intro r; exact r.elim
    · intro y p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact le_of_eq rfl
    · intro y p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact le_of_eq rfl

theorem y_gf : (startStY P n ω o L plus).GradedFinite := by
  intro p
  have hinj : Function.Injective
      (fun i : OrdIdxY (sOutY P n ω o L) => (ordIsoY P n ω o L).e.symm i.1.1) :=
    fun i j h => Subtype.ext (Subtype.ext ((ordIsoY P n ω o L).e.symm.injective h))
  refine ((sbhp_fd_ord P n ω o L p).preimage hinj.injOn).subset ?_
  intro i hi
  have hi' : (ordRT _ i.1).deg = p := hi
  rw [(ord_metaY P n ω o L i.1).1] at hi'
  exact hi'

/-! ## `PendWF` -/

theorem y_p2 : P2 (startY P n ω o L par plus) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact ⟨sbhp_buf_interval _, ⟨_, sbhp_buf_nonempty _ (rlo_val _ q.1.2.2)⟩⟩
  · show (buf ((sOrigsY P n ω o L).get q.1.1).seed.visit : Finset (Fin L)) ⊆
      (Partition.single L).phys (buf (pendRT _ q.1).visit)
    rw [sbhp_single_phys, (seed_metaY P n ω o L q.1.1).2, (pend_metaY P n ω o L q.1).2]
    exact sbhp_buf_mono (pend_lengthsY P n ω o L q.1).1
  · exact sbhp_buf_nonempty _ (rlo_val _ q.1.2.2)

theorem y_p3 (h : Hyp P par n C ω) : P3 P (startY P n ω o L par plus) := by
  have hs : 3 ≤ P.s := h.valid.three_le_s
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · show 1 ≤ ((sOrigsY P n ω o L).get q.1.1).seed.deg
    rw [(seed_metaY P n ω o L q.1.1).1]; exact (seedY P n ω o L q.1.1).positive
  · have h4 := pend_lengthsY P n ω o L q.1
    have := sbhp_len_mono h4.1
    show ((sOrigsY P n ω o L).get q.1.1).seed.deg ≤ (pendRT _ q.1).deg
    rw [(seed_metaY P n ω o L q.1.1).1, (pend_metaY P n ω o L q.1).1]
    omega
  · have h4 := pend_lengthsY P n ω o L q.1
    have hl := sbhp_len_mono h4.1
    have hd := sbhp_buf_diff (L := L) h4.1
    show ((buf (pendRT _ q.1).visit : Finset (Fin L)) \
        (Partition.single L).meeting (buf ((sOrigsY P n ω o L).get q.1.1).seed.visit)).card +
      P.s * ((sOrigsY P n ω o L).get q.1.1).seed.deg ≤ P.s * (pendRT _ q.1).deg
    rw [sbhp_single_meeting, (seed_metaY P n ω o L q.1.1).1, (seed_metaY P n ω o L q.1.1).2,
      (pend_metaY P n ω o L q.1).1, (pend_metaY P n ω o L q.1).2]
    have h5 : ((buf (pendTermY P n ω o L q.1).visit : Finset (Fin L)) \
        (buf (seedY P n ω o L q.1.1).visit)).card + (seedY P n ω o L q.1.1).degree ≤
        (pendTermY P n ω o L q.1).degree := by
      omega
    calc _ ≤ P.s * ((buf (pendTermY P n ω o L q.1).visit : Finset (Fin L)) \
        (buf (seedY P n ω o L q.1.1).visit)).card + P.s * (seedY P n ω o L q.1.1).degree := by
          have := Nat.le_mul_of_pos_left ((buf (pendTermY P n ω o L q.1).visit :
            Finset (Fin L)) \ (buf (seedY P n ω o L q.1.1).visit)).card (by omega : 0 < P.s)
          omega
      _ = P.s * (_ + _) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h5

theorem y_regBound (h : Hyp P par n C ω) : RegBound P (startY P n ω o L par plus) := by
  intro r
  have hs : 3 ≤ P.s := h.valid.three_le_s
  have h3 := seedY_short P n ω o L r.1
  have hp := (seedY P n ω o L r.1).positive
  show ((Partition.single L).meeting (buf ((sOrigsY P n ω o L).get r.1).seed.visit)).card ≤
    10 * P.s * ((sOrigsY P n ω o L).get r.1).seed.deg
  rw [sbhp_single_meeting, (seed_metaY P n ω o L r.1).1, (seed_metaY P n ω o L r.1).2]
  refine le_trans (sbhp_buf_card (L := L) (seedY P n ω o L r.1).visit) ?_
  have h3' : (seedY P n ω o L r.1).visit.len ≤ (seedY P n ω o L r.1).degree := h3
  have : 3 * (seedY P n ω o L r.1).degree ≤ P.s * (seedY P n ω o L r.1).degree :=
    Nat.mul_le_mul_right _ hs
  have e : 10 * P.s * (seedY P n ω o L r.1).degree =
      10 * (P.s * (seedY P n ω o L r.1).degree) := by ring
  rw [e]
  omega

/-- The origin interval of a live roster origin is that of `SB.start`'s origin behind it. -/
theorem origin_IY (r : OrigIdxY (sOrigsY P n ω o L)) :
    ((startY P n ω o L par plus).geo.origin r).I =
      ((start P n ω o L par plus).geo.origin (origIdxY P n ω o L r.1)).I := by
  show buf ((sOrigsY P n ω o L).get r.1).seed.visit = buf (seedY P n ω o L r.1).visit
  rw [(seed_metaY P n ω o L r.1).2]

theorem y_o (h : Hyp P par n C ω) : O (startY P n ω o L par plus) := by
  refine ⟨fun q => ?_, fun r _ hnz => ?_⟩
  · show (true && !false) = true
    rfl
  · obtain ⟨w, hw⟩ := (start_o (plus := plus) h).waits (origIdxY P n ω o L r.1) rfl hnz
    have hI := origin_IY (par := par) (plus := plus) r
    exact ⟨w, hI ▸ hw⟩

theorem y_w (h : Hyp P par n C ω) : PW.W P (startY P n ω o L par plus) :=
  fun j hj w => start_w (plus := plus) h j hj w

theorem y_ofl (h : Hyp P par n C ω) :
    OFloor (startY P n ω o L par plus) (P.a (startY P n ω o L par plus).st.k) := by
  intro r _
  have h2 : 2 ≤ P.a 1 := by
    have := h.valid.one_le_a0
    have := h.valid.a_mono (Nat.zero_lt_one)
    omega
  have : (seedY P n ω o L r.1).degree ≤ max 1 (K P) :=
    sbhp_prun_deg P.χ n (K P) (mask n ω) P.γ ω o L (K P)
      ((origs P n ω o L).get (origIdxY P n ω o L r.1)) (List.get_mem _ _)
  show ((sOrigsY P n ω o L).get r.1).seed.deg < P.a 1
  rw [(seed_metaY P n ω o L r.1).1]
  have hK : K P = P.a 1 - 1 := rfl
  rw [hK] at this
  omega

theorem y_zero : ZeroO (startY P n ω o L par plus) := by
  intro q hq
  have hz : (seedY P n ω o L q.1.1).value = 0 := by
    have : decide ((seedY P n ω o L q.1.1).value ≠ 0) = false := hq
    simpa using this
  exact sbhp_prun_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P) _ (List.get_mem _ _) hz _

theorem y_pendWF (h : Hyp P par n C ω) : PendWF P (startY P n ω o L par plus) :=
  ⟨y_p2, y_p3 h, y_regBound h, y_o h, y_w h, y_ofl h, y_zero⟩

/-! ## `RInv` -/

theorem y_ocoh (h : Hyp P par n C ω) :
    OCoh (startY P n ω o L par plus).geo (startReg P n ω o L par) := by
  intro r hl hnz
  have := start_ocoh (plus := plus) h (origIdxY P n ω o L r.1) rfl hnz
  have hI := origin_IY (par := par) (plus := plus) r
  rw [hI]
  exact this

theorem y_rinv (h : Hyp P par n C ω) :
    RInv par (startY P n ω o L par plus) (startReg P n ω o L par) where
  reg := (first_clock par (oracle P n ω o L)).1
  part := ⟨(start_pcoh P par n ω o L plus).stored, (start_pcoh P par n ω o L plus).free⟩
  table := by
    intro j K ρ hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj; cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj; cases hj
  orig := y_ocoh h
  wait := start_wΛ h

/-! ## The start invariant -/

/-- **The start with the paper's roster satisfies the start invariant** of the rule's run, under
`SB.Hyp`, P2 (M) for its live names (`P2MY`) and the inventory of the paper's roster (`InvRY`). -/
theorem startY_inv (h : Hyp P par n C ω) (h2 : P2MY P n ω o L)
    (hI : InvRY P (sOutY P n ω o L) (sOrigsY P n ω o L)) :
    RP.StartInv P ω o par (startY P n ω o L par plus) (startReg P n ω o L par) where
  clock := rfl
  inv := ⟨⟨y_j0, y_j1, y_j2, y_j3 h, y_j4 h, y_j5, y_j6 h2, y_j7 h, y_j8 h, y_j9 h, y_j10 hI⟩,
    y_ghist, y_pendWF h, y_gf, y_j10g hI⟩
  rinv := y_rinv h

end Clauses

end I1YInvB
