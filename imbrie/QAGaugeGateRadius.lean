import imbrie.QFEcBox
import imbrie.QPT2CatDef

/-! # Variation of the radius in a pair of local samples

The coordinate support includes the bond at the site just to the left
of the box. Each coordinate is charged at most once.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat
open Birth.Geometry (Ival)

namespace QAGauge.Triangle

variable {Q : Finset ℤ} {x y : crd Q → ℝ} {S : Finset (crd Q)}

def channel (Q : Finset ℤ) (x : crd Q → ℝ) (a : Fin 3) (d : ℝ) (z : ℤ) : ℝ :=
  if h : z ∈ Q then x ⟨(z,a),mem_crd h a⟩ else d

def column (S : Finset (crd Q)) (dv : crd Q → ℝ) (z : ℤ) (a : Fin 3) : ℝ :=
  ∑ c ∈ S, if c.1 = (z,a) then dv c else 0

theorem channel_sub (h : ∀ c, c ∉ S → x c = y c) (a : Fin 3) (d : ℝ) (z : ℤ) :
    |channel Q y a d z - channel Q x a d z| ≤ column S (fun c => |x c - y c|) z a := by
  have hp : 0 ≤ column S (fun c => |x c - y c|) z a :=
    Finset.sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  unfold channel
  by_cases hz : z ∈ Q
  · rw [dite_eq_left hz,dite_eq_left hz,abs_sub_comm]
    let k : crd Q := ⟨(z,a),mem_crd hz a⟩
    by_cases hk : k ∈ S
    · unfold column
      rw [Finset.sum_eq_single_of_mem k hk (fun c _ hc =>
        ite_eq_right (fun he => hc (Subtype.ext he))),ite_eq_left (show k.1 = (z,a) from rfl)]
    · rw [h k hk,sub_self,abs_zero]
      exact hp
  · rw [dite_eq_right hz,dite_eq_right hz,sub_self,abs_zero]
    exact hp

def localCost (I : Ival) (S : Finset (crd Q)) (dv : crd Q → ℝ) : ℝ :=
  ∑ c ∈ S, if I.lo - 1 ≤ c.1.1 ∧ c.1.1 ≤ I.hi then dv c else 0

theorem channel_sum (s : Finset ℤ) (a : Fin 3) (S : Finset (crd Q)) (dv : crd Q → ℝ) :
    ∑ z ∈ s, column S dv z a =
      ∑ c ∈ S, if c.1.1 ∈ s ∧ c.1.2 = a then dv c else 0 := by
  unfold column
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Prod.ext_iff]
  by_cases hh : c.1.2 = a
  · simp [hh,Finset.sum_ite_eq]
  · simp [hh]

theorem radius_columns (h : ∀ c, c ∉ S → x c = y c) (I : Ival) :
    |Birth.Records.radius I (ofSample Q y) - Birth.Records.radius I (ofSample Q x)| ≤
      localCost I S (fun c => |x c - y c|) := by
  let dv := fun c => |x c - y c|
  refine (QFEcBox.radius_sub_le _ _ _).trans ?_
  have hh : ∀ z, |field (ofSample Q y) z - field (ofSample Q x) z| ≤ column S dv z 0 :=
    channel_sub h 0 0
  have ht : ∀ z, |transverse (ofSample Q y) z - transverse (ofSample Q x) z| ≤ column S dv z 1 :=
    channel_sub h 1 1
  have hb : ∀ z, |bond (ofSample Q y) z - bond (ofSample Q x) z| ≤ column S dv z 2 :=
    channel_sub h 2 0
  refine (add_le_add (Finset.sum_le_sum fun z _ => add_le_add (hh z) (ht z))
    (Finset.sum_le_sum fun z _ => hb z)).trans ?_
  rw [Finset.sum_add_distrib,channel_sum,channel_sum,channel_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have h0 : 0 ≤ dv c := abs_nonneg _
  change _ ≤ if I.lo - 1 ≤ c.1.1 ∧ c.1.1 ≤ I.hi then dv c else 0
  have hi : c.1.1 ∈ I.sites → I.lo - 1 ≤ c.1.1 ∧ c.1.1 ≤ I.hi := by
    intro hx
    obtain ⟨hp,hq⟩ := Finset.mem_Icc.1 hx
    omega
  simp only [Finset.mem_Icc]
  generalize c.1.2 = a
  fin_cases a <;> norm_num <;> split_ifs <;> grind

end QAGauge.Triangle
