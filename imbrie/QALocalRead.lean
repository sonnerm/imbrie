import imbrie.QALocalPass
import imbrie.QAProtectedStart
import imbrie.QABalance

/-! # The last diagonal energy difference sees only atoms meeting the changed spins -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW

namespace QAProtected.Local
variable {L : ℕ}
variable {Z Z' : GState L} {H S : Finset (Fin L)} {D : Op L} {A : ℝ}
  {E : I1RLDefs.LocIso (QUNear.UL L) Z Z'}

theorem delta_supp (hx : Physical Z) (hy : Physical Z') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (j : Z.st.aIdx) : MFI.SupportedOn (I1RLDefs.aSupp Z j) (delta E j) := by
  intro z hz P
  have hne : z ∉ Z.st.part.phys (Z.st.atom j).book :=
    fun h => hz (Finset.mem_union_left _ h)
  have hne' : z ∉ Z'.st.part.phys (Z'.st.atom (QUNear.eaU E j)).book := by
    rw [QUNear.eaU_apply, E.ea_book]
    exact hne
  exact (hy.supp _ z hne' P).sub_right (hx.supp _ z hne P)

theorem at_zero (hx : Physical Z) (hy : Physical Z')
    (h : QAProtected.Covers S D 0 E) (R : Finset (Fin L) → Prop) :
    Covers H R S D 0 E := by
  obtain ⟨c, η, hl, hc, ha, hs⟩ := h
  have hn : ∀ j, 0 ≤ η j := fun j => (norm_nonneg _).trans (ha j QPGauge.Phase.one)
  refine ⟨c, η, hl, hc, ?_, hn, fun j _ => ha j, hs⟩
  intro j
  have hz := (Finset.single_le_sum (f := η) (fun i _ => hn i) (Finset.mem_univ j)).trans hs
  have hz' := (ha j QPGauge.Phase.one).trans hz
  replace hz' := le_antisymm hz' (norm_nonneg _)
  rw [QPGauge.Phase.one_U, QPGauge.cj_one_left, norm_eq_zero, sub_eq_zero] at hz'
  rw [← hz']
  exact QLPass.supp_mono (delta_supp hx hy E j) Finset.subset_union_left

theorem diff (u v : Config L) (c : Z.st.aIdx → Op L) (hc : ∑ j, c j = D)
    (e : I1RLDefs.LocIso (QUNear.UL L) Z Z') :
    (QABalance.energy Z'.st u v - QABalance.energy Z.st u v) - QUCore.dd D u v =
      ∑ j, QUCore.dd (delta e j - c j) u v := by
  rw [QABalance.sum_energy, QABalance.sum_energy,
    ← Equiv.sum_comp (QUNear.eaU e) (fun i => QUCore.dd (Z'.st.atom i).op u v), ← hc]
  simp only [QUCore.dd, delta, Matrix.sum_apply, Matrix.sub_apply, Complex.sub_re, Complex.re_sum,
    Finset.sum_sub_distrib]
  ring

theorem read (hx : Physical Z) (hy : Physical Z') {R : Finset (Fin L) → Prop}
    (hr : ∀ j, (I1RLDefs.aSupp Z j ∩ H).Nonempty → R (I1RLDefs.aSupp Z j))
    (h : Covers H R S D A E) (u v : Config L) (huv : ∀ z, z ∉ H → u z = v z) :
    |(QABalance.energy Z'.st u v - QABalance.energy Z.st u v) - QUCore.dd D u v| ≤ 2 * A := by
  obtain ⟨c, η, _, hc, hsu, hn, ha, hs⟩ := h
  rw [diff u v c hc E]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j => 2 * η j) ?_).trans ?_)
  · intro j _
    by_cases hp : (I1RLDefs.aSupp Z j ∩ H).Nonempty
    · have hb : ‖delta E j - c j‖ ≤ η j := by
        simpa only [delta, QPGauge.Phase.one_U, QPGauge.cj_one_left] using
          ha j (hr j hp) QPGauge.Phase.one
      exact (QUCore.abs_dd_le _ _ _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    · have he : ∀ z ∈ I1RLDefs.aSupp Z j ∪ Hᶜ, u z = v z := by
        intro z hz
        apply huv z
        rcases Finset.mem_union.mp hz with h1|h1
        · exact fun h2 => hp ⟨z,Finset.mem_inter.mpr ⟨h1,h2⟩⟩
        · exact Finset.mem_compl.mp h1
      have hu : MFI.SupportedOn (I1RLDefs.aSupp Z j ∪ Hᶜ) (delta E j - c j) := by
        intro z hz P
        exact (delta_supp hx hy E j z (fun h => hz (Finset.mem_union_left _ h)) P).sub_right
          (hsu j z hz P)
      rw [QUCore.dd_eq_zero_of_supp hu he, abs_zero]
      exact mul_nonneg (by norm_num) (hn j)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)

end QAProtected.Local
