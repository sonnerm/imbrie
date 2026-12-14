import imbrie.I1VFrame
import imbrie.I1WHerm
import imbrie.I1WPass
import imbrie.I1WPrim

/-!
# I1VPhys: the operations of the completed weak pass in physical values (T3-2)

Identities in `Op L` (physical value `phys X F = S^*FS`, any state):
* W8 residual: **`phys_R`**: `g^{off} + [Â_g^{ph}, D^{ph}]`.
* W10/W10′ words: **`phys_nest`**, `phys_foldl`.
* frame: **`newU_eq`**: `U ← exp(Â^{ph}) U`, `phys_skew`, `phys_Ahat_tot_skew`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1VPhys

open MBL Matrix ImbrieModel PX I1WPass I1WPrim I1VFrame I1WHerm

variable {L : ℕ}

/-! ## The operations of the weak pass with given primitives, in physical values -/

section Pass
variable (P : PX.Params) (X : PX.State L) (π : Prim X)

theorem phys_goff (i : X.ord.idx) :
    phys X (I1WPass.goff X π i) = phys X (X.ord.entry i).op - phys X (π.gd i) :=
  phys_sub X _ _

/-- **W8 in physical values**: the residual of a short principal is `g^{off} + [Â_g, D^{ph}]`. -/
theorem phys_R (i : X.ord.idx) :
    phys X (I1WPass.R P X π i) =
      if I1WPass.IsLong P X π i then phys X (X.ord.entry i).op
      else phys X (I1WPass.goff X π i) + PX.comm (phys X (Aghat P X π i)) (phys X X.D) := by
  unfold I1WPass.R
  split_ifs
  · rfl
  · rw [phys_add, phys_comm]

/-- **W10 in physical values**: a nested word is the same nest of the physical shells. -/
theorem phys_foldl {α : Type*} (a : α → Op L) (l : List α) (F₀ : Op L) :
    phys X (l.foldl (fun Y t => PX.comm (a t) Y) F₀) =
      l.foldl (fun Y t => PX.comm (phys X (a t)) Y) (phys X F₀) := by
  induction l generalizing F₀ with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [ih, phys_comm]

theorem phys_nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X π) :
    phys X (nest P X π F₀ w) =
      (List.ofFn w).foldl (fun Y t => PX.comm (phys X (Ahat P X π t.1.1 t.1.2)) Y) (phys X F₀) :=
  phys_foldl X (fun t : AccIx P X π => Ahat P X π t.1.1 t.1.2) _ _

/-- **The frame update in physical values**: `U ← e^{Â^{ph}} U` (FR Lemma F (iii), last row). -/
theorem newU_eq :
    ((I1WPass.newU P X π : unitaryGroup (Config L) ℂ) : Op L) =
      NormedSpace.exp (phys X (Ahat_tot P X π)) * (X.U : Op L) := rfl

/-- The total shell is skew in physical values. -/
theorem phys_skew {A : Op L} (h : star A = -A) : star (phys X A) = - phys X A := by
  rw [← phys_star, h]
  simp only [phys_def, mul_neg, neg_mul]

theorem phys_Ahat_tot_skew : star (phys X (Ahat_tot P X π)) = - phys X (Ahat_tot P X π) :=
  phys_skew X (Ahat_tot_skew P X π)

end Pass

end I1VPhys
