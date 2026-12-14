import imbrie.QUNvNF
import imbrie.I1OpStep

/-! # Reordering the waiting list inside an assignment

The assignment rule reads a grade, a live flag and the origin interval.
Preserving those three values suffices. In particular, the permutation
need not permute whole fibres of the origin map. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW PX.RS I1OpStep

namespace QAProtected

variable {L : ℕ} {Y : GState L}

structure Reorder (Y : GState L) where
  perm : Equiv.Perm Y.st.pend.idx
  grade : ∀ q, (Y.st.pend.entry (perm q)).grade = (Y.st.pend.entry q).grade
  live : ∀ q, Y.geo.live (Y.orig (perm q)) = Y.geo.live (Y.orig q)
  origin : ∀ q, (Y.ori (perm q)).I = (Y.ori q).I

namespace Reorder

def refl (Y : GState L) : Reorder Y := ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def trans (f g : Reorder Y) : Reorder Y :=
  ⟨f.perm.trans g.perm,fun q => (g.grade _).trans (f.grade q),
    fun q => (g.live _).trans (f.live q),fun q => (g.origin _).trans (f.origin q)⟩

def pass (f : Reorder Y) (P : Params) (π : I1WPass.Prim Y.st) :
    Reorder (FC.cpassC P Y π (QUNv.lF P Y)) where
  perm := Equiv.sumCongr (Equiv.sumCongr f.perm (Equiv.refl _)) (Equiv.refl _)
  grade := by
    rintro ((q|v)|w)
    · exact f.grade q
    · rfl
    · rfl
  live := by
    rintro ((q|v)|w)
    · exact f.live q
    · rfl
    · rfl
  origin := by
    rintro ((q|v)|w)
    · exact f.origin q
    · rfl
    · rfl

def Fixes (f : Reorder Y) (m : ℕ) := ∀ q, m ≤ (Y.st.pend.entry q).grade → f.perm q = q

theorem Fixes.pass {f : Reorder Y} {m : ℕ} (h : f.Fixes m) (P : Params) (π : I1WPass.Prim Y.st) :
    (f.pass P π).Fixes m := by
  rintro ((q|v)|w) hq
  · exact congrArg (fun z => Sum.inl (Sum.inl z)) (h q hq)
  · rfl
  · rfl

section Step
variable (f : Reorder Y) (P : Params) (R : PP.Reg) (bs : List QUO2aRun.Trip)
  (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
local notation "G" => QUO2aRun.stepDataT P Y R bs t

theorem assigned (q : Y.st.pend.idx) (C : PP.Iv) :
    AsgPend P Y C (f.perm q) ↔ AsgPend P Y C q := by
  unfold AsgPend
  rw [f.grade, f.live, f.origin]

theorem asg (q : Y.st.pend.idx) : (G).asgQ (f.perm q) = (G).asgQ q :=
  @QUNear.choose_pred (TIx L bs) (fun τ : TIx L bs => AsgPend P Y (tC τ) q)
    (fun τ : TIx L bs => AsgPend P Y (tC τ) (f.perm q))
    (funext fun τ => propext (f.assigned P q (tC τ))) _ _

theorem ret (q : Y.st.pend.idx) :
    sRet Y bs (Y.orig (f.perm q)) = sRet Y bs (Y.orig q) := by
  have he : (Y.geo.origin (Y.orig (f.perm q))).I = (Y.geo.origin (Y.orig q)).I := f.origin q
  unfold sRet
  exact decide_eq_decide.2 (by rw [f.live,he])

theorem rel (q : Y.st.pend.idx) : (G).rel (f.perm q) = (G).rel q := by
  change (decide (P.b Y.st.k ≤ (Y.st.pend.entry (f.perm q)).grade) &&
    sRet Y bs (Y.orig (f.perm q))) =
    (decide (P.b Y.st.k ≤ (Y.st.pend.entry q).grade) && sRet Y bs (Y.orig q))
  rw [f.grade, f.ret]

def step (cn : TIx L bs → Bool) : Reorder (QUO2aRun.outR G cn) where
  perm := Equiv.subtypeEquiv f.perm (by
    intro q
    change ((G).asgQ q = none ∧ (G).rel q = false) ↔
      ((G).asgQ (f.perm q) = none ∧ (G).rel (f.perm q) = false)
    rw [f.asg, f.rel])
  grade := fun q => f.grade q.1
  live := fun q => congrArg₂ (fun l r : Bool => l && !r) (f.live q.1) (f.ret bs q.1)
  origin := fun q => f.origin q.1

theorem Fixes.step {m : ℕ} (h : f.Fixes m) (cn : TIx L bs → Bool) :
    (f.step P R bs t cn).Fixes m :=
  fun q hq => Subtype.ext (h q.1 hq)

end Step
end Reorder
end QAProtected
