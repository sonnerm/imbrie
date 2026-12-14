import imbrie.QCDesc
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.PPDefs
import imbrie.PPA2

/-! # QCShal · the shallow regime of the core rows (task T2c)

**1. `CoreSep` for an admissible history.** `coreSep_of_adm`: in a history with `I1Geom.Adm par H`, for a
record `β` and a core `P` current at its clock and not inside `β.B`: `sep (P.tag) < gap (β.B, P.iv)`
(`AdmRec.clos` is `cand = .ok β.B` on the formal register; `PP.A4d.cand_closed`, first clause). The pair form
for two current cores is upstream's `I1Geom.FWF.k1` (`A · min(tags)^p < gap`).

**2. No other current guard reads the core's block, under the depth condition.**
`guard_misses_core`: for two distinct current cores `P`, `Q` of the formal register of clock `k` with
`G · t_Q ≤ A · t_P^p`: `P.iv` does not meet `Q.guard`. (Upstream `I1Geom.guards_nested` and
`I1Geom.control_scale`: a core inside another current guard has `A t_P^p < G t_Q`.)
So the context-reading configuration (a later guard over the core's block without absorbing the core) is
EXACTLY the failure of the depth condition, as a theorem on the definitions of the history.
`older_guard_misses_core`: for a current core `Q` with `t_Q ≤ t_P` NO depth condition is needed: a table born
before the core (or at its clock) never has its guard over the core's block.
`otherTablesBlind_of_cores`: `QCDesc.OtherTablesBlind X u v j₀` at a state `X` from
* `hH : I1Geom.Adm par H`, the core `P` current at clock `k`;
* `hdepth`: `G · t_Q ≤ A · t_P^p` for every current core `Q` (e.g. from `G · a_k ≤ A · m^p`);
* `huv`: the two labels agree off `clip L P.iv` (the changed sites lie in the core's block);
* `TabCoh` (NAMED hypothesis, state/register coherence with (BL) and persistence): every table atom of `X`
  other than `j₀` is supported on `clip L Q.guard` for a current core `Q ≠ P`.

**3. The "only through" theorem.** `AtomInv P₀ X₀ g X`: every atom of `X` is a table, or has the operator
and kind of an atom of the base state `X₀`, or is a positive atom of grade `≥ g`.
`atomInv_cpassC` (a pass with `g ≤ a_k`), `atomInv_outR` (a step, any rotations and table modes),
`atomInv_wRunR`: along the provider run copy from clock `k₀` on, with `g ≤ a` at every later pass clock.
So an atom of a later state that is not a table and is not an atom of the base state is a positive atom
(the promotion of a selected ordinary record of a later pass, `QCDesc.pass_atom_new`) of grade at least the
floor.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCShal
open I1WRun QUO2aRun QCDesc PP

variable {L : ℕ}

/-! ## 1. `CoreSep` -/

/-- **`CoreSep`**: in an admissible history, a core current at the clock of a record `β` and not inside
`β.B` is farther from `β.B` than its separation `⌊A t_P^p⌋`. -/
theorem coreSep_of_adm {par : RegParams} {H : List I1Geom.BirthRec} (hH : I1Geom.Adm par H)
    {β : I1Geom.BirthRec} (hβ : β ∈ H) {P : Core} (hP : P ∈ (I1Geom.fReg par H β.k).cores)
    (hns : ¬ P.iv.Sub β.B) : (par.cfg β.k).sep P.tag < β.B.gap P.iv :=
  not_le.1 ((PP.A4d.cand_closed (par.cfg β.k) _ β.C β.B (hH.2.2 β hβ).clos).1 P hP hns)

/-! ## 2. Guards and the core's block -/

/-- **An older (or equal-tag) current core never has its guard over the core's block**: no depth
condition. (Upstream `I1Geom.guards_nested`: two current guards are disjoint, or the smaller-tag guard lies
in the other guard OFF the other quantum interval.) -/
theorem older_guard_misses_core {par : RegParams} {H : List I1Geom.BirthRec}
    (hH : I1Geom.Adm par H) (k : ℕ) {P Q : Core} (hP : P ∈ (I1Geom.fReg par H k).cores)
    (hQ : Q ∈ (I1Geom.fReg par H k).cores) (hne : P ≠ Q) (h : Q.tag ≤ P.tag) :
    ¬ P.iv.Meets Q.guard := by
  intro hm
  have hPg : P.iv.Sub P.guard := ((I1Geom.fwf hH k).k3 P hP).1
  have hmeet : P.guard.Meets Q.guard := I1Geom.meets_of_sub_of_meets hPg hm
  rcases I1Geom.guards_nested hH k Q hQ P hP (Ne.symm hne) h with h1 | ⟨_, _, h3⟩
  · exact h1 (PP.A2.meets_symm hmeet)
  · exact h3 (PP.A2.meets_symm hm)

/-- **Under the depth condition no other current guard meets the core's block.** -/
theorem guard_misses_core {par : RegParams} {H : List I1Geom.BirthRec} (hH : I1Geom.Adm par H)
    (k : ℕ) {P Q : Core} (hP : P ∈ (I1Geom.fReg par H k).cores)
    (hQ : Q ∈ (I1Geom.fReg par H k).cores) (hne : P ≠ Q)
    (hdepth : par.G * Q.tag ≤ par.A * (P.tag : ℝ) ^ par.p) : ¬ P.iv.Meets Q.guard := by
  intro hm
  have hPg : P.iv.Sub P.guard := ((I1Geom.fwf hH k).k3 P hP).1
  have hmeet : P.guard.Meets Q.guard := I1Geom.meets_of_sub_of_meets hPg hm
  rcases le_total P.tag Q.tag with h | h
  · rcases I1Geom.guards_nested hH k P hP Q hQ hne h with h1 | ⟨_, h2, _⟩
    · exact h1 hmeet
    · have hsub : P.iv.Sub Q.guard := PP.A2.sub_trans hPg h2
      have := I1Geom.control_scale hH k hP hQ hne hsub
      linarith
  · exact older_guard_misses_core hH k hP hQ hne h hm

/-- **`OtherTablesBlind` in the shallow regime.** -/
theorem otherTablesBlind_of_cores {par : RegParams} {H : List I1Geom.BirthRec}
    (hH : I1Geom.Adm par H) (k : ℕ) {P : Core} (hP : P ∈ (I1Geom.fReg par H k).cores)
    (hdepth : ∀ Q ∈ (I1Geom.fReg par H k).cores,
      par.G * Q.tag ≤ par.A * (P.tag : ℝ) ^ par.p)
    {X : State L} {u v : Config L} {j₀ : X.aIdx}
    (huv : ∀ x, x ∉ clip L P.iv → u x = v x)
    (hcoh : ∀ j, j ≠ j₀ → (X.atom j).IsTable →
      ∃ Q ∈ (I1Geom.fReg par H k).cores, Q ≠ P ∧
        MFI.SupportedOn (clip L Q.guard) (X.atom j).op) :
    OtherTablesBlind X u v j₀ := by
  refine otherTablesBlind_of_supp fun j hj ht => ?_
  obtain ⟨Q, hQ, hQP, hsupp⟩ := hcoh j hj ht
  refine ⟨clip L Q.guard, hsupp, fun x hx => huv x fun hxP => ?_⟩
  have hdis : Disjoint (clip L P.iv) (clip L Q.guard) :=
    I1UBirth.disjoint_clip (guard_misses_core hH k hP hQ (Ne.symm hQP) (hdepth Q hQ))
  exact Finset.disjoint_left.1 hdis hxP hx

/-! ## 3. The atoms of a later state -/

/-- **Every atom of `X` is a table, or an atom of the base state `X₀` (operator and kind), or a positive
atom of grade `≥ g`.** -/
def AtomInv (X₀ : State L) (g : ℕ) (X : State L) : Prop :=
  ∀ j : X.aIdx, (X.atom j).IsTable ∨
    (∃ j₀ : X₀.aIdx, (X.atom j).op = (X₀.atom j₀).op ∧
      HEq (X.atom j).kind (X₀.atom j₀).kind) ∨
    ∃ (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)),
      (X.atom j).kind = .pos p x α I0 ∧ g ≤ p

theorem atomInv_refl (X₀ : State L) (g : ℕ) : AtomInv X₀ g X₀ :=
  fun j => Or.inr (Or.inl ⟨j, rfl, HEq.rfl⟩)

/-- **A pass keeps `AtomInv`** when the floor is at most the scale `a_k` of its clock: old atoms verbatim,
new atoms are promotions of selected records, of grade `≥ a_k`. -/
theorem atomInv_cpassC (P : PX.Params) (X₀ : State L) (g : ℕ) (Y : GState L)
    (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) (hg : g ≤ P.a Y.st.k)
    (h : AtomInv X₀ g Y.st) : AtomInv X₀ g (PX.FC.cpassC P Y π lng).st := by
  intro a
  rcases a with j | i
  · exact h j
  · refine Or.inr (Or.inr ⟨(Y.st.ord.entry i.1).grade, (Y.st.ord.entry i.1).anchor,
      (Y.st.ord.entry i.1).weight, Y.st.part.phys (Y.st.ord.entry i.1).book, rfl, ?_⟩)
    have hsel : i.1 ∈ Weak.sel P Y.st := (Finset.mem_filter.1 i.2).1
    exact hg.trans (res_grade_bounds P Y ⟨i.1, hsel⟩).1

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : (stepDataT P Z R' bs t).tIdx → Bool)

/-- A new table of the step is a table atom of the output, whatever the table mode. -/
theorem out_new_isTable (τ : (stepDataT P Z R' bs t).tIdx) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inr τ)).IsTable := by
  refine ⟨(stepDataT P Z R' bs t).tCore τ, (stepDataT P Z R' bs t).rho τ, ?_⟩
  show (cond (cn τ)
      (⟨canonTab ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).Atab τ),
        .table ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).rho τ),
        {(stepDataT P Z R' bs t).tCell τ}⟩ : Atom L (stepDataT P Z R' bs t).part.n)
      ((stepDataT P Z R' bs t).toStrongData.out.atom (.inr τ))).kind = _
  cases cn τ <;> rfl

/-- **A step keeps `AtomInv`** (any rotations, any table modes): unassigned atoms keep operator and kind,
new atoms are tables. -/
theorem atomInv_outR (X₀ : State L) (g : ℕ) (h : AtomInv X₀ g Z.st) :
    AtomInv X₀ g (outR (stepDataT P Z R' bs t) cn).st := by
  intro a
  rcases a with j | τ
  · rcases h j.1 with h1 | ⟨j₀, h2, h3⟩ | ⟨p, x, α, I0, h4, h5⟩
    · obtain ⟨K, ρ, hK⟩ := h1
      exact Or.inl ⟨K, ρ, hK⟩
    · exact Or.inr (Or.inl ⟨j₀, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨p, x, α, I0, h4, h5⟩)
  · exact Or.inl (out_new_isTable P Z R' bs t cn τ)

end Step

/-- **`AtomInv` along the provider run copy** from the clock `k₀` on: every atom of the state at a later
clock is a table, an atom of the state at clock `k₀`, or a positive atom of grade `≥ g`, provided `g` is at
most the scale of every pass clock in between. -/
theorem atomInv_wRunR (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode)
    (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (k₀ g : ℕ)
    (hg : ∀ N, k₀ ≤ N → g ≤ W.P.a (wRunR par W R cn ω o Y0 F0 H N).Y.st.k) :
    ∀ N, k₀ ≤ N → AtomInv (wRunR par W R cn ω o Y0 F0 H k₀).Y.st g
      (wRunR par W R cn ω o Y0 F0 H N).Y.st := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact atomInv_refl _ g
  | succ N hN ih =>
    rw [wRunR_succ]
    exact atomInv_outR W.P _ _ _ _ _ _ g (atomInv_cpassC W.P _ g _ _ _ (hg N hN) ih)

end QCShal
