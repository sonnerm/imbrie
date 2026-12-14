import imbrie.FCStart
import imbrie.FCGenHyp
import imbrie.I1RPRun
import imbrie.I1XReach

/-! # LRDefs · root definitions of Lemma RL for the canonical formal run (round LR)

Design `LR_design.md`, work order `LR_workorder.md`, log `LR_log.md`. No `sorry` in this file.

* `fRun`: the canonical formal run `I1JPass.opRunF` at a history `H`, mask `μ`, sample `ω`, from the canonical
  start `FC.fstartY` and the empty register (FC decisions 1–2; `CC.empty` as in `FH.legal_adm`).
* `MaskAgree L Q o μ μ'`: the masks agree on the sites of `Λ` inside `Q` (FR's `μ ∩ Q = μ′ ∩ Q`).
* `StartReach P P' r`: the start's names inside the margin-`r` interior of `Q` are determined by the mask on
  `Q` (item LR2 proves `∃ r`).
* `MInv P g Y`: the metadata invariants the run carries (no value): those of `I1RPRun.NearInv`, (P2), and for
  positive atoms the (J2) cell clause, an interval `I⁰`, (J7) and the grade bound `p < g`.
* `BoxConst`, `LRParHyp`: the parameter side of (R1): positive atoms at clock `j` have diameter
  `≤ ⌈C_ph a⌉ + 2·max(1, ⌊G a⌋)`, and the box schedule must absorb it; `LRParHyp` = `FC.LegalRunHyp` plus the
  two conditions of `FH.adm_fk` and `⌈C_ph⌉ + 2⌈G⌉ + 2 ≤ s.c` (`s.c = C_inv + K_cmp + 3`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR

open MBL ImbrieModel PX PX.PW PX.FH I1RPRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The canonical formal run at a history -/

/-- **The canonical formal run** at the history `H`, mask `μ`, sample `ω`: `opRunF` from `FC.fstartY` (PX
clock 1) and the empty register, tags `(FPar.ofReg par).a`. -/
abbrev fRun (P : Params) (D : RS.Diag L) (par : PP.RegParams) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) (H : FH.Hist) (j : ℕ) : GState L :=
  I1JPass.opRunF P D (FPar.ofReg par).a (FC.fstartY P n μ ω o L plus) CC.empty H j

/-! ## Masks and the start -/

/-- **The masks agree on the sites of `Λ = Fin L` (offset `o`) inside `Q`.** -/
def MaskAgree (L : ℕ) (Q : PP.Iv) (o : ℤ) (μ μ' : ℤ → Bool) : Prop :=
  ∀ i : Fin L, Q.lo ≤ (i.val : ℤ) → (i.val : ℤ) ≤ Q.hi → μ (o + i.val) = μ' (o + i.val)

/-- **The start's names inside the margin-`r` interior of `Q` are determined by the mask on `Q`** (any
numerics, samples, `plus`). -/
def StartReach (P P' : Params) (r : ℕ) : Prop :=
  ∀ (L : ℕ) (n n' : Numerics) (μ μ' : ℤ → Bool) (ω ω' : Disorder) (o : ℤ) (plus : Config L) (Q : PP.Iv),
    MaskAgree L Q o μ μ' →
      I1RLDefs.LocRel (Finset.univ.filter fun i : Fin L =>
          Q.lo + (r : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) + (r : ℤ) ≤ Q.hi)
        (FC.fstartY P n μ ω o L plus) (FC.fstartY P' n' μ' ω' o L plus)

/-! ## The metadata invariant -/

/-- **Pending bases are bookings** (`GF.RosterSt.pendBk`). -/
def PendBk (Y : GState L) : Prop := ∀ q, Y.st.part.IsBooking (Y.st.pend.entry q).base

/-- **Pending records are finitely many per grade** (`GF.RosterSt.pendGF`). -/
def PendGF (Y : GState L) : Prop := ∀ p, Set.Finite {q | (Y.st.pend.entry q).grade = p}

/-- **The metadata invariants along the canonical run** at grade bound `g` (`g = a_k` before the pass of
clock `k`, `g = b_k = a_{k+1}` after it). No value is read. -/
structure MInv (P : Params) (g : ℕ) (Y : GState L) : Prop where
  gf : Y.st.GradedFinite
  book : I1RPShell.Book Y
  bb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base
  p2 : PW.P2 Y
  posCell : ∀ j p x α I0, (Y.st.atom j).kind = .pos p x α I0 →
    x ∈ I0 ∧ ∀ c ∈ (Y.st.atom j).book, (Y.st.part.cell c ∩ I0).Nonempty
  posIv : ∀ j p x α I0, (Y.st.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0
  posLen : ∀ j p x α I0, (Y.st.atom j).kind = .pos p x α I0 → (I0.card : ℝ) ≤ P.Cph * p
  posGrade : ∀ j p x α I0, (Y.st.atom j).kind = .pos p x α I0 → p < g
  pendBk : PendBk Y
  pendGF : PendGF Y

theorem MInv.nearInv {P : Params} {g : ℕ} {Y : GState L} (h : MInv P g Y) : NearInv P Y :=
  ⟨I1RPRun.selFin_of_gf h.gf, h.book, h.bb⟩

/-! ## The parameter side of (R1) -/

/-- **The box schedule absorbs the diameter of positive atoms** at every clock of the canonical run (state `j`
is at PX clock `1 + j`; its cells are at most `max 1 ⌊G a⌋` sites, item LR5). -/
def BoxConst (P : Params) (par : PP.RegParams) (s : I1XScript.Sch) : Prop :=
  ∀ j : ℕ, ⌈P.Cph * (P.a (1 + j) : ℝ)⌉₊ + 2 * max 1 ((FPar.ofReg par).gl ((FPar.ofReg par).a j)) ≤
    s.c * s.a j

/-- **The parameter bundle of Lemma RL**: `FC.LegalRunHyp`, the two conditions of `FH.adm_fk` (monotone tags,
`2⌊G a⌋ ≤ ⌊A a^p⌋`), the schedule of the boxes at the run's tags, and (R1) in parameter form. -/
structure LRParHyp (P : Params) (par : PP.RegParams) (n : Numerics) (C θ0 β' : ℝ) (K : Count.Consts)
    (s : I1XScript.Sch) : Prop where
  run : FC.LegalRunHyp P par n C θ0 β' K
  amono : Monotone (FPar.ofReg par).a
  hsep : ∀ k, 2 * (FPar.ofReg par).gl ((FPar.ofReg par).a k) ≤ (FPar.ofReg par).sep ((FPar.ofReg par).a k)
  sa : ∀ j, s.a j = par.a (j + 1)
  boxc : ⌈P.Cph⌉₊ + 2 * ⌈par.G⌉₊ + 2 ≤ s.c

end PX.LR
