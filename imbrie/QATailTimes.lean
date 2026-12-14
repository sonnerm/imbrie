import imbrie.QATailMotion
import imbrie.QPBXTermsCRun

/-! # Conjugation clocks of the exposed expression tree

The bound decreases at every conjugation. Unassigned atoms and their connector
subtrees can be much older than the state where they are used.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPBXTC

namespace QATail

variable {L : ℕ} {d : ℕ → Op L} {j : ℕ} {Y : GState L} {e : CExP Y}

def Timed (d : ℕ → Op L) (j : ℕ) : CEx L → Prop
  | .tex _ | .leaf .. | .res .. => True
  | .note _ a | .pinch a | .offd a => Timed d j a
  | .conj T a => ∃ k < j, T = d k ∧ Timed d k a
  | .word _ a _ as => Timed d j a ∧ ∀ k, Timed d j (as k)
  | .shell σ _ _ a _ _ as => σ.clock ≤ j ∧ Timed d j a ∧ ∀ k, Timed d j (as k)

theorem Timed.mono {a : CEx L} {n : ℕ} (h : Timed d j a) (le : j ≤ n) :
    Timed d n a := by
  induction a with
  | tex | leaf | res => trivial
  | pinch _ ih | offd _ ih | note _ _ ih => exact ih h
  | conj =>
    obtain ⟨k, hk, rfl, ht⟩ := h
    exact ⟨k, lt_of_lt_of_le hk le, rfl, ht⟩
  | word _ _ _ _ ih is => exact ⟨ih h.1, fun k => is k (h.2 k)⟩
  | shell _ _ _ _ _ _ _ ih is =>
    exact ⟨le_trans h.1 le, ih h.2.1, fun k => is k (h.2.2 k)⟩

structure Pack (d : ℕ → Op L) (j : ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Timed d j (e.ord i)
  pend : ∀ q, Timed d j (e.pend q)
  atom : ∀ a, Timed d j (e.atom a)

theorem Pack.pass (h : Pack d j e) (P : Params) : Pack d j (e.pass P j) := by
  have shell : ∀ x, Timed d j (cshellEx P j e x) :=
    fun x => ⟨le_rfl, h.ord _, fun k => h.atom _⟩
  have seed : ∀ s, Timed d j (cseedEx P j e s) := by
    intro s
    unfold cseedEx
    split
    · exact h.ord _
    · exact h.ord _
    · exact h.ord _
    · trivial
    · exact h.ord _
  have word : ∀ w, Timed d j (cwordEx P j e w) :=
    fun w => ⟨seed _, fun k => shell _⟩
  constructor
  · intro x
    change Timed d j (cexPassOrd P j e x)
    rcases x with a | b
    · exact h.ord _
    · exact word _
  · intro x
    change Timed d j (cexPassPend P j e x)
    rcases x with (a | b | c | p) | z
    · exact h.pend _
    · trivial
    · exact word _
    · exact ⟨h.pend _, fun k => shell _⟩
    · exact ⟨True.intro, fun k => shell _⟩
  · intro x
    change Timed d j (cexPassAtom P e x)
    rcases x with a | i
    · exact h.atom _
    · exact h.ord _

theorem Pack.step (h : Pack d j e) (g : GData Y) (eq : (g.Tall : Op L) = d j) :
    Pack d (j+1) (e.step g) := by
  constructor
  · intro x
    change Timed d (j+1) (cexStepOrd e g x)
    rcases x with i | q
    · exact ⟨j, Nat.lt_succ_self j, eq, h.ord i⟩
    · exact ⟨j, Nat.lt_succ_self j, eq, h.pend q.1⟩
  · intro q
    exact ⟨j, Nat.lt_succ_self j, eq, h.pend _⟩
  · intro x
    change Timed d (j+1) (cexStepAtom e g x)
    rcases x with a | t
    · exact (h.atom a.1).mono (Nat.le_succ j)
    · trivial

theorem at_run (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    Pack (turn F γ ω L) j (texCAt F γ ω L j) := by
  unfold texCAt
  induction j with
  | zero => exact ⟨fun _ => True.intro, fun _ => True.intro, fun _ => True.intro⟩
  | succ j ih =>
    rw [texCW]
    exact (ih.pass _).step _ rfl

end QATail
