import imbrie.SHDefs
import imbrie.RPZero

/-! # SH · `HardInv` is preserved by the weak pass, by every gated step, and along `runStW`

* `hardInv_gpassZ`: the (ZN) pass of the rule (`RP.gpassZ`) keeps `HardInv`, **for every
  `Params`** (no hypothesis: the new bookings contain old ordinary bookings by definition).
* `hardInv_out`: every gated step (`PW.IsGated`, the interface; no condition on the gate, the
  diagonalisation or the register) keeps `HardInv` when `b_k ≥ 2`.
* `hardInv_runStW`: from any start with `HardInv`, along `RP.runStW` at every step, for every
  `Diag` and every `GateRule`, under `P.Valid` only. -/

noncomputable section
open scoped Classical

namespace PX.SH

open ImbrieModel PX.PW PX.RS PX.RP

variable {τ0 : ℝ} {ω : Disorder} {o : ℤ} {L : ℕ}

/-! ## Monotonicity -/

theorem HardIn.mono {S T : Finset (Fin L)} (h : HardIn τ0 ω o S) (hST : S ⊆ T) :
    HardIn τ0 ω o T := by
  obtain ⟨x, hx, hh⟩ := h
  exact ⟨x, hST hx, hh⟩

/-- A hard site of the physical booking survives rebooking onto any partition. -/
theorem HardIn.rebook {Pt Q : Partition L} {B : Finset (Fin Pt.n)}
    (h : HardIn τ0 ω o (Pt.phys B)) : HardIn τ0 ω o (Q.phys (Pt.rebook Q B)) :=
  h.mono (Pt.phys_subset_rebook Q B)

theorem HardIn.phys_mono {Pt : Partition L} {B C : Finset (Fin Pt.n)}
    (h : HardIn τ0 ω o (Pt.phys B)) (hBC : B ⊆ C) : HardIn τ0 ω o (Pt.phys C) :=
  h.mono (Pt.phys_mono hBC)

/-! ## The weak pass -/

section Pass
variable (P : Params) (X : State L)

theorem subset_layer (K : Finset (Fin X.part.n)) : K ⊆ Weak.layer X K :=
  Finset.subset_union_left

/-- `Σ_g ⊆ B_g`. -/
theorem book_subset_base (i : X.ord.idx) : (X.ord.entry i).book ⊆ Weak.base X i :=
  (subset_layer X _).trans (subset_layer X _)

/-- The booking of a seed contains the booking of its record, for every seed kind. -/
theorem book_subset_sBook (s : Weak.Seed P X) : (X.ord.entry s.1.1).book ⊆ Weak.sBook P X s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl
  · exact book_subset_base X i
  · exact book_subset_base X i

/-- `Σ_g ⊆ Σ_t`. -/
theorem book_subset_tBook (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (X.ord.entry i).book ⊆ Weak.tBook X i t :=
  Finset.subset_union_left

/-- The booking of a word contains the booking of its seed's record. -/
theorem book_subset_wBook (w : Weak.Word P X) :
    (X.ord.entry w.2.1.1.1.1).book ⊆ Weak.wBook P X w :=
  (book_subset_sBook P X _).trans Finset.subset_union_left

/-- The extent of a `q`-word contains the booking of the principal of its first shell. -/
theorem book_subset_qext (w : QWord P X) :
    (X.ord.entry (w.shells ⟨0, w.2.2.1⟩).1.1).book ⊆ w.ext := by
  refine (book_subset_tBook X _ (w.shells ⟨0, w.2.2.1⟩).1.2).trans ?_
  refine Finset.subset_union_right.trans' ?_
  intro c hc
  exact Finset.mem_biUnion.2 ⟨⟨0, w.2.2.1⟩, Finset.mem_univ _, hc⟩

theorem book_subset_zext (w : ZWord P X) : (X.ord.entry w.seed).book ⊆ w.ext :=
  (book_subset_base X _).trans Finset.subset_union_left

variable {P X}

/-- The ordinary ledger of the pass (`ordW'`, shared by `gpass` and `gpassZ`). -/
theorem hard_ordW' (h : RT.HardBooked τ0 ω o X) :
    ∀ i, HardIn τ0 ω o (X.part.phys ((ordW' P X).entry i).book) := by
  rintro (i | w)
  · exact h i.1
  · exact HardIn.phys_mono (h _) (book_subset_wBook P X w.1)

/-- The new pending records of `gpass` (`R_g`, `R`-words, `q`-words): all carry a hard site. -/
theorem hard_newEntry (h : RT.HardBooked τ0 ω o X) :
    ∀ n, HardIn τ0 ω o (X.part.phys (newEntry P X n).base) := by
  rintro (i | w | w)
  · exact HardIn.phys_mono (h i.1) (book_subset_base X i.1)
  · exact HardIn.phys_mono (h _) (book_subset_wBook P X w.1)
  · exact HardIn.phys_mono (h _) (book_subset_qext P X w)

/-- **The rule's (ZN) weak pass (`gpassZ`) keeps `HardInv`**, for every `Params`. -/
theorem hardInv_gpassZ {Y : GState L} (h : HardInv τ0 ω o Y) : HardInv τ0 ω o (gpassZ P Y) := by
  refine ⟨hard_ordW' h.ord, ?_⟩
  rintro ((q | n) | z) hq
  · exact h.pend q hq
  · exact hard_newEntry h.ord n
  · exact HardIn.phys_mono (h.ord _) (book_subset_zext P Y.st z)

end Pass

/-! ## The gated step -/

section Step
variable {P : Params} {Z : GState L}

/-- **Every gated step keeps `HardInv`** when `b_k ≥ 2`. Ordinary records and pending records that
stay are rebooked; a released record is booked on its rebooked extent and has grade `≥ b ≥ 2`
(S5′). No clause of the gate, of the diagonalisation or of the register is used. -/
theorem hardInv_out (g : GData Z) (hg : IsGated P g) (hb : 2 ≤ P.b Z.st.k)
    (h : HardInv τ0 ω o Z) : HardInv τ0 ω o g.out := by
  refine ⟨?_, ?_⟩
  · rintro (i | q)
    · exact HardIn.rebook (h.ord i : HardIn τ0 ω o _)
    · have hgr := (hg.rel q.1 q.2.2).2.1
      exact (h.pend q.1 (hb.trans hgr)).rebook
  · intro q hq
    exact (h.pend q.1 hq).rebook

end Step

/-! ## Along the run -/

/-- `b_k ≥ 2` for a valid schedule (`a_0 ≥ 1`, strictly increasing). -/
theorem two_le_b {P : Params} (hP : P.Valid) (k : ℕ) : 2 ≤ P.b k := by
  have h1 : P.a 0 ≤ P.a k := hP.a_mono.monotone (Nat.zero_le k)
  have h2 : P.a k < P.a (k + 1) := hP.a_mono (Nat.lt_succ_self k)
  have h3 := hP.one_le_a0
  show 2 ≤ P.a (k + 1)
  omega

section Run
variable {P : Params} {par : PP.RegParams} (D : Diag L) (gate : GateRule L)

/-- One step of `runStW` (pass `gpassZ`, then `safeDataZ`, gated by construction) keeps
`HardInv`. -/
theorem hardInv_safeZ (hP : P.Valid) {Y : GState L} (R : PP.Reg) (h : HardInv τ0 ω o Y) :
    HardInv τ0 ω o (safeDataZ P par D gate Y R).out :=
  hardInv_out _ (safeZ_isGated P par D gate hP.a_mono Y R) (two_le_b hP _) (hardInv_gpassZ h)

/-- **`HardInv` along the rule's run from any start with `HardInv`**: every `Diag`, every
`GateRule`, every register; hypothesis `P.Valid` only. -/
theorem hardInv_runStW (hP : P.Valid) {Y0 : GState L} {R0 : PP.Reg}
    (h0 : HardInv τ0 ω o Y0) (j : ℕ) : HardInv τ0 ω o (runStW P par D gate Y0 R0 j).1 := by
  induction j with
  | zero => exact h0
  | succ j ih => exact hardInv_safeZ D gate hP _ ih

end Run

end PX.SH
