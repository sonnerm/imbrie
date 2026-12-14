import imbrie.BlockStage
import imbrie.RunWitness
import imbrie.BlockStageReopen

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open Prefix RegularRun
open Birth.Stage (Cutoff Numerics)

def physicalWords {L : ℕ} (j : ℕ) : List (Regular L) → List (Word L)
  | [] => []
  | x :: xs => ⟨j,[],x.degree,x.value⟩ :: physicalWords (j+1) xs

theorem physical_sum {L : ℕ} (xs : List (Regular L)) (j : ℕ) :
    sumWords (physicalWords j xs) = total xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.value + ·) (ih (j+1))

theorem physical_hermitian {L : ℕ} (xs : List (Regular L)) (j : ℕ) :
    ∀ x ∈ physicalWords j xs, x.value.IsHermitian := by
  induction xs generalizing j with
  | nil => simp [physicalWords]
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact regular_hermitian y
    · exact ih _ x hx

structure Window where
  χ : Cutoff
  n : Numerics
  ω : Disorder
  o : ℤ
  γ : ℝ
  β : ℝ
  Cdim : ℝ
  a : ℕ
  b : ℕ
  c : ℕ

namespace Window
def trial₁ (w : Window) := trial w.χ w.n w.ω w.o w.γ w.β w.Cdim w.a w.b
def first (w : Window) := RegularRun.run w.χ w.n w.ω w.o w.γ w.β w.Cdim w.a w.b
def block (w : Window) := w.trial₁.block w.ω w.o w.b
def opened (w : Window) := reopen (w.c-1) w.first.regular.tail
  (run_indexed w.χ w.n w.ω w.o w.γ w.β w.Cdim w.a w.b)
def words (w : Window) := w.first.regular.listed ++ w.opened.words

def stage (w : Window) : Stage 1 where
  frame := oneCell (block_hermitian w.trial₁ w.ω w.o w.b) (birthGate w.block w.first.birthThreshold)
  χ := w.χ
  cutoff x := RegularRun.δ w.n w.ω w.o x.degree
  paid := max 1 ⌊w.β*w.b⌋₊
  a := w.b
  b := w.c
  listed := physicalWords 0 w.words
  high := w.opened.tail.value

def next? (w : Window) : Option (Stage 1) :=
  if w.trial₁.decision w.ω w.o w.b = .born then some w.stage else none

def unitary (w : Window) := w.stage.rotation (physical_hermitian w.words 0) * w.first.U

theorem exact_at_birth (w : Window) (hb : w.trial₁.decision w.ω w.o w.b = .born) :
    w.next? = some w.stage ∧
    (w.unitary : Op 1)*boxHam w.γ w.ω w.o 1*star (w.unitary : Op 1) =
      w.stage.reference + w.stage.regular + w.stage.pending := by
  refine ⟨by simp [next?,hb],?_⟩
  have hr : w.first.ref = .strong w.block ∧ w.first.pending = [] := by
    change (finish w.ω w.o w.b w.trial₁).ref = _ ∧ (finish w.ω w.o w.b w.trial₁).pending = _
    simp only [finish,hb,↓reduceIte,block,and_self]
  have first := RegularRun.run_exact w.χ w.n w.ω w.o w.γ w.β w.Cdim w.a w.b
  change (w.first.U : Op 1)*_*star (w.first.U : Op 1) =
    w.first.ref.value w.ω w.o + w.first.regular.value + pendingTotal (w.first.pending.map _) at first
  rw [hr.1,hr.2] at first
  simp only [Reference.value,List.map_nil,pendingTotal,List.sum_nil,add_zero] at first
  have reopenEq : total w.opened.words + w.opened.tail.value = w.first.regular.tail.value := reopen_exact ..
  have v : sumWords w.stage.listed+w.stage.high = w.first.regular.value := by
    change sumWords (physicalWords 0 w.words) + w.opened.tail.value = _
    rw [physical_sum,words,total_append,add_assoc,reopenEq]
    rfl
  have eq := w.stage.exact
  rw [v,show w.stage.frame.E = w.block from oneCell_E ..,← first] at eq
  change (exp w.stage.A*(w.first.U : Op 1))*_*star (exp w.stage.A*(w.first.U : Op 1)) = _
  simpa only [star_mul,star_exp,w.stage.skew (physical_hermitian w.words 0),conjugate,mul_assoc] using eq

end Window

namespace Sample
open RegularRun.Spin.Sample
def window : Window := ⟨χ,num,ω,0,γ,9/10,3,3,4,6⟩

theorem second_stage :
    window.next? = some window.stage ∧
    (window.unitary : Op 1)*boxHam γ ω 0 1*star (window.unitary : Op 1) =
      window.stage.reference + window.stage.regular + window.stage.pending :=
  window.exact_at_birth decision_born

end Sample
end ImbrieModel.BlockStage
