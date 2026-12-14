import imbrie.QAEncoderFlatSplit

/-! # Shell charges at creation and at the root -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat.Meter
variable {L m : ℕ} {f : Frame L}

def Covered (f : Frame L) (e : QPBXTC.CEx L) (w : ℕ) :=
  ∀ τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e, ∀ p, Live f τ p →
    ∃ D, f.reach (slim τ) p ⊆ D ∧ 19 * QPBXFlow.hullLen D ≤ 10797 * w

variable {d k : ℕ} {σ : QPBXT.SInfo L} {cc : ℝ} {κ : Config L → Config L → ℝ}
  {e : QPBXTC.CEx L} {nums : Fin m → QPBXTC.NumD L} {es : Fin m → QPBXTC.CEx L} {b : ℝ} {bs : Fin m → ℝ}

theorem shell_cost (he : Bound f d e b) (hb : ∀ i, Bound f d (es i) (bs i))
    (hn : (QPBXT.img σ.S).Nonempty) (hm : m ≤ 2)
    {τ : QPBXTC.CLEx L} (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) (.shell σ cc κ e m nums es))
    {p : List ℕ} (hp : Live f τ p) {H : Finset ℤ} {c : ℤ}
    (hs : f.reach (slim τ) p ⊆ H) (hc : c ∈ H) :
    (f.fee (slim τ) p c : ℝ) ≤ b + ∑ i, bs i + (3 * d + 24) * Digits.size H := by
  obtain ⟨z,a,y,y',as,_,ha,_,hk,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  have h₀ : Live f a (p ++ [0,0]) := by
    refine ⟨hp.slots.2.1,?_⟩
    rw [Launch.atC_append p _ _ hp.atPath,Launch.atC,Launch.atC_nil]
  have h₁ (i) : Live f (as i) (p ++ [i.val+1]) := by
    refine ⟨(hp.slots.2.2 i).2.2,?_⟩
    simp only [Launch.atC_append p _ _ hp.atPath,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil]
  have hmove := carrier (f := f) (cc := cc) (κ := κ) (nums := nums) hn hm z.1 z.2
    (slim a) y y' (fun i => slim (as i)) p hs hc
  simp only [Frame.reach,slim,QPBXTC.CLEx.toL,QPBXTC.stdPlanC,QREBAnc.reachC,List.append_assoc,List.cons_append,List.nil_append] at hs
  have hseed : QPBXT.img σ.S ∪ f.reach (slim a) (p ++ [0,0]) ⊆ H :=
    subset_union_left.trans (subset_union_right.trans (subset_union_left.trans hs))
  have hsub (i : Fin m) : f.reach (slim (as i)) (p ++ [i.val+1]) ⊆ H :=
    subset_union_right.trans ((subset_biUnion_of_mem
      (fun j : Fin m => QPBXT.img (∅ : Finset (Fin L)) ∪ f.reach (slim (as j)) (p ++ [j.val+1]))
      (mem_univ i)).trans (subset_union_right.trans hs))
  have hmin : (QPBXT.img σ.S).min' hn ∈ H := hseed (mem_union_left _ (min'_mem _ hn))
  have hp₀ := he.2 _ ha _ h₀ H _ (subset_union_right.trans hseed) hmin
  have hp₁ := sum_le_sum (s := @univ (Fin m) _) fun i _ => (hb i).2 _ (hk i) _ (h₁ i) H _
    (hsub i) (start_in (hsub i) hc)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp₁
  have hm' : (m:ℝ) * (d * Digits.size H) ≤ 2 * (d * Digits.size H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  refine (Nat.cast_le.mpr hmove).trans ?_
  push_cast
  linarith only [hp₀,hp₁,hm']

theorem bound_generator (k : ℕ) {w : ℕ}
    (he : Bound f (7*k) e (rate k * w)) (hb : ∀ i, Bound f (7*k) (es i) (bs i))
    (hw : Covered f (.shell σ cc κ e m nums es) w)
    (hn : (QPBXT.img σ.S).Nonempty) (hm : m ≤ 2) (hscale : 19 * Anchors.unit k ≤ 20 * w) :
    Gen f k (.shell σ cc κ e m nums es) (middle k * w + ∑ i, bs i) := by
  refine ⟨add_nonneg (mul_nonneg ((rate_nonneg k).trans (rate_mid k)) (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => (hb i).1),?_⟩
  intro τ hτ p hp c
  obtain ⟨H,hr,hd⟩ := hw τ hτ p hp
  have hmin : Digits.start (slim τ) c ∈ QPBXEncF.usubF (slim τ).toL := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
    rw [slim]
    erw [Digits.shell_start _ _ _ _ _ _ _ _ _ _ _ _ hn c]
    exact mem_union_left _ (mem_union_right _ (mem_union_left _ (min'_mem _ hn)))
  refine ⟨hmin,?_⟩
  have hcost := shell_cost he hb hn hm hτ hp hr (hr (QREBAnc.usubF_sub_reachC _ _ _ _ hmin))
  have hh : 8 * (QPBXFlow.hullLen (f.reach (slim τ) p) : ℝ) / Anchors.unit k ≤ 8 * QPBXFlow.hullLen H / Anchors.unit k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Reserve.hull_mono hr)
      (by norm_num)) (Anchors.unit_pos k).le
  have hfee := Anchors.shell_rate k hd hscale
  change (18*(k:ℝ)+6) * Digits.size H + 4*(k+6) + 8*QPBXFlow.hullLen H / Anchors.unit k ≤ _ at hfee
  unfold rate at hcost
  unfold middle
  push_cast at hcost
  linarith only [hcost,hh,hfee,Nat.cast_nonneg (α := ℝ) k,
    show (0:ℝ) ≤ 8*QPBXFlow.hullLen H / Anchors.unit k by positivity,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) (Digits.size H))]

end QAEncoder.Flat.Meter
