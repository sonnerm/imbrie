import imbrie.QAPairSector
import imbrie.QAPairRoster
import imbrie.QAJetLength

/-! # One localized move gives all three finite-sector sums -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun PX PX.FC
open ImbrieModel.Birth.Stage (Numerics)
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem Reg.width {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L} {c : ℝ}
    (h : Reg J c f y) (hs : Prefix.Inventory.Short (f J.x)) : y.visit.len ≤ y.deg := by
  have he := I1ZSkel.sk_eq_iff.mp (h.1 J.x)
  rw [← he.2.1, ← he.1]
  exact hs

theorem at_visit {a y : I1ZRoster.RT L} {z : ℤ} (h : I1ZDefs.KeepZ a) (ha : a.visit ≤ y.visit)
    (hs : y.visit.len ≤ y.deg) (hv : Hit z y) {φ : Fin L → ℝ}
    (hφ : ∀ i, φ i ≤ |(((i.val : ℤ) - z : ℤ) : ℝ)|) :
    φ (I1ZDefs.rlo a h) ≤ y.deg := by
  rcases hv with hv|hv
  · exact QAJet.inside_anchor h ha hs hv (fun i => (hφ i).trans (le_add_of_nonneg_right zero_le_one))
  · refine QAJet.inside_anchor h ha hs hv (fun i => (hφ i).trans ?_)
    push_cast
    rw [show (i.val:ℝ) - z = ((i.val:ℝ) - (z + 1)) + 1 by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_one])

variable {P : PX.Params} {n : Numerics} {o : ℤ} (A : Move (QUJetPref.setup P n o))
structure Bounds (A : Move (QUJetPref.setup P n o)) (W ε us : ℝ) (σ : QRS4C.Sec) : Prop where
  W0 : 0 ≤ W
  ε0 : 0 < ε
  slope1 : (m (QUJetPref.setup P n o))⁻¹ * (K (QUJetPref.setup P n o))⁻¹ * 1 ≤ W
  slope : (m (QUJetPref.setup P n o))⁻¹ * (K (QUJetPref.setup P n o))⁻¹ * 98 ≤ W
  decay : base (QUJetPref.setup P n o) ≤ ε ^ us
  ratio : base (QUJetPref.setup P n o) * I1YInvR.Dpre P < 1
  atoms : budget A (I1YInvR.Dpre P) 1 ≤ σ.a
  ords : budget A (I1YInvR.Dpre P) 1 ≤ σ.o
  pending : budget A (I1YInvR.Dpre P) 98 ≤ σ.p

theorem columns (L : ℕ) {W ε us : ℝ} {σ : QRS4C.Sec} (h : Bounds A W ε us σ)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (hdv : ∑ k ∈ S, dv k = A.δ)
    (hφ : ∀ k ∈ S, ∀ i, φ k i ≤ |(((i.val : ℤ) - A.z : ℤ) : ℝ)|) :
    QFEtStart.PrefTwoG P n A.mask A.x A.y o L W ε us S φ dv σ := by
  have ha := fun i : I1YDefs.PosIdxY (sOutYm P A.mask o L) => pos P n o L A i.1
  have ho := fun i : I1YDefs.OrdIdxY (sOutYm P A.mask o L) => ord P n o L A i.1
  have hp := fun i : I1YDefs.PendIdxY (sOrigsYm P A.mask o L) => pend P n o L A i.1
  have hB : 0 ≤ I1YInvR.Dpre P := zero_le_one.trans (I1YInvR.Dpre_one_le P)
  refine ⟨fun _ i => rate A 1 (I1ZDefs.posRT _ i.1), fun _ i => rate A 1 (I1ZDefs.ordRT _ i.1),
    fun _ i => rate A 98 (I1ZDefs.pendRT _ i.1), fun _ i => (ha i).op.1,
    fun _ i => (ho i).op.1, fun _ i => (hp i).op.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← Finset.mul_sum, hdv]
    exact (ha i).op.2
  · intro i
    rw [← Finset.mul_sum, hdv]
    exact (ho i).op.2
  · intro i
    rw [← Finset.mul_sum, hdv]
    exact (hp i).op.2
  · intro b hb i
    apply rate_env A h.W0 h.ε0 zero_le_one h.slope1 h.decay
    exact fun hv => (QAJet.floor_le _ i _).trans (at_visit i.1.2 (Ival.le_rfl' _) ((ha i).width (QAJet.pos_short i.1)) hv (hφ b hb))
  · intro b hb i
    apply rate_env A h.W0 h.ε0 zero_le_one h.slope1 h.decay
    exact fun hv => at_visit i.1.2 (Ival.le_rfl' _) ((ho i).width (QAJet.ord_short i.1)) hv (hφ b hb)
  · intro b hb i
    apply rate_env A h.W0 h.ε0 (by norm_num) h.slope h.decay
    exact fun hv => at_visit i.1.2.2
      (I1YInvR.yPrun_visit (SB.K P) A.mask o (SB.K P) _ (List.get_mem _ i.1.1) i.1.2.1)
      ((hp i).width (QAJet.pend_short i.1)) hv (hφ b hb)
  · exact fun _ _ u => (sector (QAJet.pos_through P A.mask o L) hB one_pos ha (fun i => (Rat.cast_pos.mpr (I1YInvA.posRTY_pos P o L A.mask i)).le) h.ratio u).trans h.atoms
  · exact fun _ _ u => (sector (QAJet.ord_through P A.mask o L) hB one_pos ho (fun i => (Rat.cast_pos.mpr (I1YInvA.ordRTY_pos P o L A.mask i)).le) h.ratio u).trans h.ords
  · exact fun _ _ u => (sector (QAJet.pend_through P A.mask o L) hB (by norm_num) hp (fun i => (Rat.cast_pos.mpr (I1YInvA.pendRTY_pos P o L A.mask i)).le) h.ratio u).trans h.pending

theorem column (L : ℕ) {W ε us : ℝ} {σ : QRS4C.Sec} (h : Bounds A W ε us σ)
    {κ : Type} (k : κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (hdv : dv k = A.δ)
    (hφ : ∀ i, φ k i ≤ |(((i.val : ℤ) - A.z : ℤ) : ℝ)|) :
    QFEtStart.PrefTwoG P n A.mask A.x A.y o L W ε us {k} φ dv σ :=
  columns A L h {k} φ dv (by rwa [Finset.sum_singleton]) (by simpa using hφ)

end QAPair

