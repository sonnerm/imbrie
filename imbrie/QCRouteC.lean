import imbrie.QCShal
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QCDesc
import imbrie.PPDefs
import imbrie.PPA2

/-! # QCRouteC · the statement side of route C (task T4): ring births, classification, creation step

Route C compares, item by item, the own run at `x` (run A) and the gauge run of base `x` at `y = dil S u x`
(run B), both inputs in `QCDom.DStar`. Targets for the two-run induction:

**(a) Ring births.**
* `sRot_eq_of_birthOp`: the rule's rotation of a birth reads the state ONLY through its birth matrix.
* (R1), exact form: `RingBirthEq P Z Z' ring`: the two runs have the same birth matrix at every ring birth
  of the step; then the two ring rotations coincide (`ringRot_eq`), and a record moved by them has the same
  partner difference after the step as before.
* (R1), bound form: `RingMoveBound TA TB qA qB δ`: `‖TA qA TA* − TB qB TB*‖ ≤ ‖qA − qB‖ + δ`. For unitaries
  it holds with `δ = 2 ‖TA − TB‖ ‖qB‖` (not compiled here). NOTE: `‖TA − TB‖` for a ring birth is NOT
  controlled by the difference of the birth matrices on the row domain: the gap of a ring birth is not
  tested there. So item-level ring inertness has to deliver `RingBirthEq` (or equality of the two rotations
  on the supports of the records they move), not a Lipschitz bound.
* (R1), the form for the pair (own run at `x`, gauge run at `y`), through the intermediate run at the input
  `y` with the ring rotations of `x`: `conj_sub_common` (with a COMMON ring rotation the partner difference is
  conjugated, not enlarged) and the named skeleton statement `RingZoneSep` (a pending record whose extent
  meets a ring guard stays off the tested guards and off the changed sites). See the report.
* (R2): `NoRingOverCore par H k P ring`: no ring core current at clock `k` has its guard over the core's
  block; `noRingOverCore_of_depth`: it follows from the depth condition `G t_Q ≤ A t_P^p` for the ring cores
  (`QCShal.guard_misses_core`).

**(b) The classification theorem** (replaces `OtherTablesBlind` + depth).
* `unassigned_blind`: at the core's step, an unassigned non-table atom supported on its booking is blind to
  two labels that agree off the core's block (it would be assigned otherwise: `RS.AsgAtom`).
* `classify`: with `QCShal.AtomInv X₀ g X` and the non-table atoms of the base state blind, an atom of `X`
  that is NOT blind to the two labels is a table or a positive atom of grade `≥ g`.
* **`classify_routeC`**: at the row's state, with the history admissible, the core `P` current, the labels
  agreeing off `clip L P.iv`, and `hcoh` (every other table is supported on the guard of a current core
  `Q ≠ P`): an atom other than the core's table that is not blind to the two labels is
  (i) a positive atom of grade `≥ g`, or
  (ii) the table of a current core `Q` with `t_P < t_Q` whose guard meets the core's block, and then
  `A t_P^p < G t_Q` (the deep configuration; upstream `I1Geom.control_scale`).
  Tables of older cores never occur (no depth condition: `QCShal.older_guard_misses_core`).
  What is NOT in the theorem and stays a named target: in case (ii), "the assigned items of that table that
  read a changed site have grade `≥ m`, or were moved by a ring birth" (`LaterTableItems`).

**(c) The creation step.** `ResidualTwoRun`: the two-run bound of the residual of a selected ordinary record,
`‖R_g − R_g'‖ ≤ W ε^{(u − κ − κ_B) p_g} · d`, `d` the distance of the two inputs plus the frame distance of
the EARLIER tested births: the form the per-item budget consumes (a named Prop; not proved).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCRouteC
open I1OpStep QUO2aRun QCDesc QCShal PP

variable {L : ℕ}

/-! ## (a) Ring births -/

/-- **The rotation of a birth reads the state only through its birth matrix.** -/
theorem sRot_eq_of_birthOp (P : PX.Params) (D : Diag L) {Z Z' : GState L} {C B : PP.Iv}
    (h : birthOp P Z C B = birthOp P Z' C B) : sRot P D Z C B = sRot P D Z' C B := by
  unfold sRot
  rw [h]

/-- **(R1), exact form**: the two runs have the same birth matrix at every ring birth of the step. -/
def RingBirthEq (P : PX.Params) (Z Z' : GState L) (ring : List Trip) : Prop :=
  ∀ b ∈ ring, birthOp P Z b.1 b.2.1 = birthOp P Z' b.1 b.2.1

/-- Under `RingBirthEq` the two ring rotations coincide. -/
theorem ringRot_eq (P : PX.Params) (D : Diag L) {Z Z' : GState L} {ring : List Trip}
    (h : RingBirthEq P Z Z' ring) :
    ∀ b ∈ ring, sRot P D Z b.1 b.2.1 = sRot P D Z' b.1 b.2.1 :=
  fun b hb => sRot_eq_of_birthOp P D (h b hb)

/-- **(R1), bound form** (named statement): the partner difference of a record after it is conjugated by
the two rotations is its partner difference before plus `δ`. -/
def RingMoveBound (TA TB : unitaryGroup (Config L) ℂ) (qA qB : Op L) (δ : ℝ) : Prop :=
  ‖(TA : Op L) * qA * star (TA : Op L) - (TB : Op L) * qB * star (TB : Op L)‖ ≤ ‖qA - qB‖ + δ

/-- **With a COMMON rotation the partner difference is conjugated, not enlarged**: if the two runs use the same
unitary at a (ring) birth, the difference of the two conjugated records is the conjugate of their
difference (so its operator norm is unchanged). -/
theorem conj_sub_common (T : unitaryGroup (Config L) ℂ) (a b : Op L) :
    (T : Op L) * a * star (T : Op L) - (T : Op L) * b * star (T : Op L) =
      (T : Op L) * (a - b) * star (T : Op L) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- **(R1), the form to add to a same-input zone agreement** (named statement; a SKELETON condition): a
pending record whose extent meets a ring guard has its extent disjoint from the guards of the tested births
and from the changed sites. -/
def RingZoneSep (Z : GState L) (ringG testedG : List (Finset (Fin L)))
    (changed : Finset (Fin L)) : Prop :=
  ∀ q : Z.st.pend.idx,
    (∃ G ∈ ringG, ¬ Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) G) →
    (∀ G ∈ testedG, Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) G) ∧
      Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) changed

/-- **(R2)**: no ring core current at clock `k` has its guard over the core's block. -/
def NoRingOverCore (par : RegParams) (H : List I1Geom.BirthRec) (k : ℕ) (P : Core)
    (ring : Core → Prop) : Prop :=
  ∀ Q ∈ (I1Geom.fReg par H k).cores, ring Q → ¬ P.iv.Meets Q.guard

/-- (R2) follows from the depth condition at the ring cores. -/
theorem noRingOverCore_of_depth {par : RegParams} {H : List I1Geom.BirthRec}
    (hH : I1Geom.Adm par H) (k : ℕ) {P : Core} (hP : P ∈ (I1Geom.fReg par H k).cores)
    (ring : Core → Prop) (hne : ∀ Q, ring Q → P ≠ Q)
    (hdepth : ∀ Q ∈ (I1Geom.fReg par H k).cores, ring Q →
      par.G * Q.tag ≤ par.A * (P.tag : ℝ) ^ par.p) :
    NoRingOverCore par H k P ring :=
  fun Q hQ hr => guard_misses_core hH k hP hQ (hne Q hr) (hdepth Q hQ hr)

/-! ## (b) The classification -/

/-- **At a step, an unassigned non-table atom is blind to labels that agree off the block of a birth of the
step** (if its booking met the block it would be assigned). -/
theorem unassigned_blind (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) {j : Z.st.aIdx}
    (hj : (stepDataT P Z R' bs t).asgA j = none) (hnt : ¬ (Z.st.atom j).IsTable)
    (hsupp : MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op)
    {u v : Config L} (huv : ∀ x, x ∉ clip L (tB τ) → u x = v x) :
    ((Z.st.atom j).op u u).re = ((Z.st.atom j).op v v).re := by
  have hna : ¬ ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j := by
    intro hex
    have hj' : (if h : ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j then some (Classical.choose h)
        else none) = none := hj
    simp only [hex, ↓reduceDIte] at hj'
    exact absurd hj' (Option.some_ne_none _)
  have hdis : Disjoint (Z.st.part.phys (Z.st.atom j).book) (clip L (tB τ)) :=
    I1UBirth.disjoint_phys fun hc => hna ⟨τ, (I1UBirth.asgAtom_iff hnt).2 hc⟩
  exact blind_of_supported hsupp fun x hx => huv x (Finset.disjoint_left.1 hdis hx)

/-- **An atom of a later state that is not blind to the two labels is a table or a positive atom of grade
`≥ g`**, when the non-table atoms of the base state are blind. -/
theorem classify {X₀ X : State L} {g : ℕ} (hinv : AtomInv X₀ g X) {u v : Config L}
    (hbase : ∀ j₀ : X₀.aIdx, ¬ (X₀.atom j₀).IsTable →
      ((X₀.atom j₀).op u u).re = ((X₀.atom j₀).op v v).re)
    (j : X.aIdx) (hread : ((X.atom j).op u u).re ≠ ((X.atom j).op v v).re) :
    (X.atom j).IsTable ∨
      ∃ (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)),
        (X.atom j).kind = .pos p x α I0 ∧ g ≤ p := by
  rcases hinv j with h1 | ⟨j₀, hop, hk⟩ | h3
  · exact Or.inl h1
  · by_cases ht : (X₀.atom j₀).IsTable
    · obtain ⟨K, ρ, hK⟩ := ht
      exact Or.inl ⟨K, ρ, by rw [eq_of_heq hk, hK]⟩
    · exfalso
      apply hread
      rw [hop]
      exact hbase j₀ ht
  · exact Or.inr h3

/-- **The classification of route C.** At the row's state: an atom other than the core's table that is not
blind to the two row labels is a positive atom of grade `≥ g`, or the table of a LATER current core whose
guard is over the core's block (and then `A t_P^p < G t_Q`). -/
theorem classify_routeC {par : RegParams} {H : List I1Geom.BirthRec} (hH : I1Geom.Adm par H)
    (k : ℕ) {P : Core} (hP : P ∈ (I1Geom.fReg par H k).cores) {X₀ X : State L} {g : ℕ}
    (hinv : AtomInv X₀ g X) {u v : Config L} {j₀ : X.aIdx}
    (huv : ∀ x, x ∉ clip L P.iv → u x = v x)
    (hbase : ∀ i : X₀.aIdx, ¬ (X₀.atom i).IsTable →
      ((X₀.atom i).op u u).re = ((X₀.atom i).op v v).re)
    (hcoh : ∀ j, j ≠ j₀ → (X.atom j).IsTable →
      ∃ Q ∈ (I1Geom.fReg par H k).cores, Q ≠ P ∧
        MFI.SupportedOn (clip L Q.guard) (X.atom j).op)
    (j : X.aIdx) (hj : j ≠ j₀) (hread : ((X.atom j).op u u).re ≠ ((X.atom j).op v v).re) :
    (∃ (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)),
        (X.atom j).kind = .pos p x α I0 ∧ g ≤ p) ∨
      ((X.atom j).IsTable ∧ ∃ Q ∈ (I1Geom.fReg par H k).cores, P.tag < Q.tag ∧
        P.iv.Meets Q.guard ∧ par.A * (P.tag : ℝ) ^ par.p < par.G * Q.tag) := by
  rcases classify hinv hbase j hread with ht | hp
  · right
    obtain ⟨Q, hQ, hQP, hsupp⟩ := hcoh j hj ht
    have hmeet : P.iv.Meets Q.guard := by
      by_contra hno
      apply hread
      exact blind_of_supported hsupp fun x hx => huv x fun hxP =>
        Finset.disjoint_left.1 (I1UBirth.disjoint_clip hno) hxP hx
    have hlt : P.tag < Q.tag := by
      by_contra hle
      exact older_guard_misses_core hH k hP hQ (Ne.symm hQP) (not_lt.1 hle) hmeet
    refine ⟨ht, Q, hQ, hlt, hmeet, ?_⟩
    have hPg : P.iv.Sub P.guard := ((I1Geom.fwf hH k).k3 P hP).1
    rcases I1Geom.guards_nested hH k P hP Q hQ (Ne.symm hQP) hlt.le with h1 | ⟨_, h2, _⟩
    · exact absurd (I1Geom.meets_of_sub_of_meets hPg hmeet) h1
    · exact I1Geom.control_scale hH k hP hQ (Ne.symm hQP) (PP.A2.sub_trans hPg h2)
  · exact Or.inl hp

/-- **The remaining target in case (ii)** (named statement): the items assigned to a later table that are not
blind to the two labels have grade `≥ m`, or were moved by a ring birth (`moved`). -/
def LaterTableItems (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) (u v : Config L) (m : ℕ)
    (moved : Z.st.pend.idx → Prop) : Prop :=
  ∀ q : Z.st.pend.idx, (stepDataT P Z R' bs t).asgQ q = some τ →
    ((Z.st.pend.entry q).op u u).re ≠ ((Z.st.pend.entry q).op v v).re →
    m ≤ (Z.st.pend.entry q).grade ∨ moved q

/-! ## (c) The creation step -/

/-- **The two-run bound of a residual at its creation** (named statement, the form the per-item budget
consumes): the residuals of the partner selected records `i`, `i'` of two pass states differ by at most
`W ε^{(u − κ − κ_B) p} · d`, `p` the grade and `d` the distance of the two inputs plus the frame distance of
the earlier tested births. -/
def ResidualTwoRun (P : PX.Params) (Y Y' : GState L) (π : I1WPass.Prim Y.st)
    (π' : I1WPass.Prim Y'.st) (lng : Y.st.ord.idx → Prop) (lng' : Y'.st.ord.idx → Prop)
    (i : Y.st.ord.idx) (i' : Y'.st.ord.idx) (W ε u κ κB d : ℝ) : Prop :=
  ‖PX.FC.R P Y.st π lng i - PX.FC.R P Y'.st π' lng' i'‖ ≤
    W * ε ^ ((u - κ - κB) * ((Y.st.ord.entry i).grade : ℝ)) * d

end QCRouteC
