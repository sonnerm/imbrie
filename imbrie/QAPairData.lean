import imbrie.QFEtStartCollar
import imbrie.QAPairBound
import imbrie.QULaRoster
import imbrie.QUJetOcc

/-! # Moving one disorder coordinate with fixed hard mask -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel ImbrieModel.CrowdedRun
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair

def rad (o : ℤ) (ω : Disorder) (I : Ival) :=
  Birth.Records.radius (Prefix.Inventory.box o I) ω

def cap (o : ℤ) (ω : Disorder) (I : Ival) := min 1 (rad o ω I)

def Ray (o : ℤ) (x y : Disorder) (I : Ival) (t : ℝ) : Prop :=
  0 < t ∧ Birth.Records.AgreeOn (Prefix.Inventory.box o I) (QFEtStartCollar.dilω t x) y

structure Move (D : Setup) where
  x : Disorder
  y : Disorder
  mask : ℤ → Bool
  z : ℤ
  δ : ℝ
  δ0 : 0 ≤ δ
  τ0 : 0 < D.n.τ0
  τ1 : D.n.τ0 ≤ 1
  e0 : 0 < D.n.ε ^ D.n.κpre
  e1 : D.n.ε ^ D.n.κpre ≤ 1
  χ0 : ∀ t, |D.χ.χ t| ≤ 1
  χ1 : ∀ t, |deriv D.χ.χ t| ≤ 24
  tx : ∀ i, D.o ≤ i → |transverse x i| ≤ 1
  ty : ∀ i, D.o ≤ i → |transverse y i| ≤ 1
  tr : ∀ i, |transverse y i - transverse x i| ≤ δ
  de : ∀ {L : ℕ} (s : Config L), |bareEnergy y D.o s - bareEnergy x D.o s| ≤ δ
  cut : ∀ I, |rad D.o y I - rad D.o x I| ≤ δ
  away : ∀ I : Ival, ¬ (I.Mem z ∨ I.Mem (z+1)) →
    Birth.Records.AgreeOn (Prefix.Inventory.box D.o I) x y
  lower : ∀ {L} (a : I1ZRoster.RT L), QULa.HardRT mask D.o a → 0 ≤ a.visit.lo →
    ¬ Birth.Records.AgreeOn (Prefix.Inventory.box D.o a.visit) x y →
    (¬ ∃ t, Ray D.o x y a.visit t) →
    D.n.τ0 ≤ rad D.o x a.visit ∧ D.n.τ0 ≤ rad D.o y a.visit

variable {D : Setup} {L : ℕ}
def m (D : Setup) := D.n.τ0 * D.n.ε ^ D.n.κpre
def K (D : Setup) := 75 / m D
def base (D : Setup) := 2 * |D.γ| * K D
def wt (D : Setup) (c : ℝ) (y : I1ZRoster.RT L) := (K D)⁻¹ * base D ^ y.deg * (c * (y.wt : ℝ))

variable (J : Move D)
include J in
theorem Move.mp : 0 < m D := mul_pos J.τ0 J.e0
include J in
theorem Move.mu : m D ≤ 1 := (mul_le_of_le_one_left J.e0.le J.τ1).trans J.e1
include J in
theorem Move.kp : 0 < K D := div_pos (by norm_num) J.mp

def Scales (J : Move D) {b : Bool} (f : Disorder → Prefix.Term L b) (y : I1ZRoster.RT L) : Prop :=
  ∀ t, Ray D.o J.x J.y y.visit t → ∀ s,
    (f J.y).row s = (if b then 1 else t) * (f J.x).row s

def Reg (J : Move D) (c : ℝ) {b : Bool} (f : Disorder → Prefix.Term L b) (y : I1ZRoster.RT L) : Prop :=
  (∀ x, I1ZSkel.skOf (f x) = y.sk) ∧
    (Prefix.Inventory.Local D.o J.x J.y (f J.x) (f J.y) ∧ 0 ≤ y.visit.lo ∧ Scales J f y) ∧
    ∀ s, Bound (J.δ / m D)
      (if b then 1 else cap D.o J.x y.visit) (if b then 1 else cap D.o J.y y.visit)
      (if b then K D * wt D c y else wt D c y) ((f J.x).row s) ((f J.y).row s)

theorem cap_le (o : ℤ) (ω : Disorder) (I : Ival) : cap o ω I ≤ 1 := min_le_left _ _
theorem cap_mono (o : ℤ) (ω : Disorder) {I I' : Ival} (h : I ≤ I') :
    cap o ω I ≤ cap o ω I' := min_le_min_left _ (QUJetOcc.radius_box_mono o h ω)

end QAPair
