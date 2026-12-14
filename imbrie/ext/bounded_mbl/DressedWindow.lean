import imbrie.ext.bounded_mbl.DressedDenominators
import imbrie.ext.bounded_mbl.IslandRepair
import imbrie.ext.bounded_mbl.UniformSectorRepair

/-! # A local rotation in the diagonal background produced by the island sweeps -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- If the dressed differences are local, a gap test with the exterior spins
frozen to zero suffices for an exact gate in the full dressed background. -/
theorem LocalEnergyDifferences.rotate_controlled_uniform {L : ℕ} (c : Composition L) (b : Fin c.length)
    {e : Config L → ℝ} {F : Finset (Fin L)}
    (localE : LocalEnergyDifferences e F (HeavyTail.blockSites c b))
    {R : Op L} (hs : ControlledOn F (HeavyTail.blockSites c b) R) (hh : R.IsHermitian)
    {g v : ℝ} (hg : 0 < g) (hv : ‖R‖ ≤ v) (hsmall : 8*v ≤ g)
    (gap : ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j = t j) →
      (∀ j ∉ HeavyTail.blockSites c b, s j = 0) → g ≤ |e s-e t|) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F (HeavyTail.blockSites c b) (S : Op L) ∧
      (inEigenbasis S (diagonal (fun s => (e s : ℂ)) + R)).IsDiag ∧
      ‖(S : Op L)-1‖ ≤ 8*v/g := by
  classical
  let W := HeavyTail.blockSites c b
  let emb (s : Config (c.blocksFun b)) := (WeakLink.blockEquiv c).symm
    (Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s)
  have res (s) (d : Fin c.length) : WeakLink.blockRes c d (emb s) =
      Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s d :=
    congrFun ((WeakLink.blockEquiv c).apply_symm_apply (Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s)) d
  have hin (s) (x) : emb s (c.embedding b x) = s x :=
    congrFun ((res s b).trans (Function.update_self ..)) x
  have hout (s) (j : Fin L) (hj : j ∉ W) : emb s j = 0 := by
    obtain ⟨d,x,rfl⟩ := WeakLink.exists_embedding_eq c j
    have hne : d ≠ b := by rintro rfl; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.index_embedding ..⟩)
    exact congrFun ((res s d).trans (Function.update_of_ne hne ..)) x
  have restrict (s : Config L) : emb (WeakLink.blockRes c b s) = splice W s 0 := by
    funext j
    by_cases hj : j ∈ W
    · obtain ⟨d,x,rfl⟩ := WeakLink.exists_embedding_eq c j
      have he := (Finset.mem_filter.mp hj).2
      rw [c.index_embedding] at he
      subst d
      simp only [splice,hj,ite_true,hin,WeakLink.blockRes]
    · simp [hout _ _ hj,splice,hj]
  let f := Finset.univ.filter fun x => c.embedding b x ∈ F
  let E := fun s => e (emb s)
  obtain ⟨B,hB,hherm,hn,hflip⟩ := compress_operator_with_flips c b hs.support (Finset.Subset.refl _) hs.flips
  have sep (s t : Config (c.blocksFun b)) (hne : s ≠ t) (outside : ∀ j ∉ f, s j = t j) :
      g ≤ |E s-E t| := by
    apply gap (emb s) (emb t) (fun he => hne (funext fun x => by simpa only [hin] using congrFun he (c.embedding b x)))
    · intro j hj
      by_cases hjW : j ∈ W
      · obtain ⟨d,x,rfl⟩ := WeakLink.exists_embedding_eq c j
        have he := (Finset.mem_filter.mp hjW).2
        rw [c.index_embedding] at he
        subst d
        rw [hin,hin]
        exact outside x (by simpa [f] using hj)
      · rw [hout _ _ hjW,hout _ _ hjW]
    · exact hout s
  obtain ⟨U,hU,⟨d,hdiag⟩,unear⟩ := uniform_sector_repair f E B (hherm hh) hflip hg sep
    (hn.trans hv) (by linarith [(norm_nonneg _).trans hv])
  let S := HeavyTail.blockUnit c b U
  have hS : ControlledOn (f.map (c.embedding b).toEmbedding) W S.val :=
    controlled_blockOp c b f hU
  have hd : S.val*WeakLink.blockOp c b (diagonal (fun s => (E s:ℂ))+B)*star S.val =
      diagonal (fun s => d (WeakLink.blockRes c b s)) := by
    rw [show S.val=WeakLink.blockOp c b U.val from HeavyTail.blockUnit_coe ..,
      HeavyTail.star_blockOp,← WeakLink.blockOp_mul,← WeakLink.blockOp_mul,hdiag,WeakLink.blockOp_diagonal]
  have hnear : ‖S.val-1‖ ≤ 8*v/g := by
    rw [show S.val=WeakLink.blockOp c b U.val from HeavyTail.blockUnit_coe ..,
      ← WeakLink.blockOp_one c b,← HeavyTail.blockOp_sub]
    exact (HeavyTail.norm_blockOp_le c b _).trans unear
  have sub : f.map (c.embedding b).toEmbedding ⊆ F := by
    rintro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hx).2
  have ctrl := hS.mono sub (Finset.Subset.refl _)
  let shift (s : Config L) : ℂ := (e s:ℂ)-(E (WeakLink.blockRes c b s):ℂ)
  have hcomm : Commute (S : Op L) (diagonal shift) := by
    ext s t
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : ∀ j ∉ F, s j = t j
    · have h := localE s t he 0
      rw [← restrict,← restrict] at h
      have eq : shift s = shift t := by
        dsimp [shift,E]
        exact_mod_cast (show e s-e (emb (WeakLink.blockRes c b s)) = e t-e (emb (WeakLink.blockRes c b t)) by linarith)
      rw [eq,mul_comm]
    · push Not at he
      rw [ctrl.flips _ _ he,zero_mul,mul_zero]
  have split : diagonal (fun s => (e s : ℂ)) + R =
      WeakLink.blockOp c b (diagonal (fun s => (E s : ℂ))+B) + diagonal shift := by
    rw [WeakLink.blockOp_add,WeakLink.blockOp_diagonal,hB]
    have he : diagonal (fun s => (e s : ℂ)) =
        diagonal (fun s => (E (WeakLink.blockRes c b s) : ℂ)) + diagonal shift := by
      rw [diagonal_add]
      congr 1; funext s; change _ = _ + (_-_); ring
    rw [he]; abel
  refine ⟨S,ctrl,?_,hnear⟩
  · rw [split,inEigenbasis,mul_add,add_mul,hcomm.eq,Matrix.mul_assoc (diagonal shift),
      show (S : Op L)*star (S : Op L) = 1 from Unitary.coe_mul_star_self S,mul_one,hd]
    exact (isDiag_diagonal _).add (isDiag_diagonal _)

theorem LocalEnergyDifferences.rotate_controlled {L : ℕ} (c : Composition L) (b : Fin c.length)
    {e : Config L → ℝ} {F : Finset (Fin L)}
    (localE : LocalEnergyDifferences e F (HeavyTail.blockSites c b))
    {R : Op L} (hs : ControlledOn F (HeavyTail.blockSites c b) R) (hh : R.IsHermitian)
    {g v : ℝ} (hg : 0 < g) (hv : ‖R‖ ≤ v) (hsmall : 8*v ≤ g)
    (gap : ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j = t j) →
      (∀ j ∉ HeavyTail.blockSites c b, s j = 0) → g ≤ |e s-e t|) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F (HeavyTail.blockSites c b) (S : Op L) ∧
      (inEigenbasis S (diagonal (fun s => (e s : ℂ)) + R)).IsDiag ∧
      ‖(S : Op L)-1‖ ≤ 4*2^F.card*v/g := by
  have hv0 := (norm_nonneg R).trans hv
  rcases F.eq_empty_or_nonempty with rfl|nonempty
  · have diag : R.IsDiag := by
      intro s t ne
      obtain ⟨j,diff⟩ := Function.ne_iff.mp ne
      exact hs.flips _ _ ⟨j,by simp,diff⟩
    refine ⟨1,⟨flipsIn_one _,fun _ _ _ => Commute.one_right _⟩,?_,?_⟩
    · simpa [inEigenbasis] using (isDiag_diagonal (fun s => (e s:ℂ))).add diag
    · simp; positivity
  obtain ⟨S,ctrl,diag,near⟩ := localE.rotate_controlled_uniform c b hs hh hg hv hsmall gap
  refine ⟨S,ctrl,diag,near.trans ?_⟩
  have two : (2:ℝ)^1 ≤ 2^F.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_pos.mpr nonempty)
  rw [pow_one] at two
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hv0) hg.le

theorem LocalEnergyDifferences.rotate {L : ℕ} (c : Composition L) (b : Fin c.length)
    {e : Config L → ℝ} {F : Finset (Fin L)} (hF : F ⊆ HeavyTail.blockSites c b)
    (localE : LocalEnergyDifferences e F (HeavyTail.blockSites c b))
    {R : Op L} (hs : MFI.SupportedOn F R) (hh : R.IsHermitian)
    {g v : ℝ} (hg : 0 < g) (hv : ‖R‖ ≤ v) (hsmall : 8*v ≤ g)
    (gap : ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j = t j) →
      (∀ j ∉ HeavyTail.blockSites c b, s j = 0) → g ≤ |e s-e t|) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F (HeavyTail.blockSites c b) (S : Op L) ∧
      (inEigenbasis S (diagonal (fun s => (e s : ℂ)) + R)).IsDiag ∧
      ‖(S : Op L)-1‖ ≤ 4*2^F.card*v/g := by
  apply localE.rotate_controlled c b ⟨?_,hs.mono hF⟩ hh hg hv hsmall gap
  have fix := WeakLink.localize_eq_of_commute R F fun j hj P => (hs j hj P).symm
  exact fun _ _ ⟨_,out,ne⟩ => fixed_apply_eq_zero fix out ne

/-- An independently dressed physical interval supplies reference energies for
the local test, including intervals containing failed centers. It suffices to
compare transition energies with the exterior fixed once. The tolerance is
independent of additive energy shifts within spectator sectors. -/
theorem BoxSep.dressed_window_reference {J Δ δ γ g : ℝ} {ω : Disorder} {o L : ℕ}
    (c : Composition L) (b : Fin c.length)
    (hbox : BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) g)
    (hg : 0 < g) (hδ : 0 < δ) (hγ : 0 < γ) (hJ : |J| ≤ secondHopping δ γ)
    (hrepair : 4*((c.blocksFun b)*secondError J δ γ) ≤ g) :
    let η := (c.blocksFun b)*secondError J δ γ
    ∃ (P : unitaryGroup (Config (c.blocksFun b)) ℂ) (E : Config (c.blocksFun b) → ℝ),
      ‖inEigenbasis P (boxHam J Δ ω (o+c.sizeUpTo b) (c.blocksFun b)) -
        diagonal (fun s => (E s : ℂ))‖ ≤ η ∧
      ∀ {e : Config L → ℝ} {F : Finset (Fin L)}, F ⊆ HeavyTail.blockSites c b →
        LocalEnergyDifferences e F (HeavyTail.blockSites c b) →
        ∀ {R : Op L}, MFI.SupportedOn F R → R.IsHermitian → ∀ {v ε : ℝ},
          ‖R‖ ≤ v → 0 < g-2*η-ε → 8*v ≤ g-2*η-ε →
          (∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j = t j) →
            (∀ j ∉ HeavyTail.blockSites c b, s j = 0) →
            |(E (WeakLink.blockRes c b s)-E (WeakLink.blockRes c b t))-(e s-e t)| ≤ ε) →
          ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F (HeavyTail.blockSites c b) (S : Op L) ∧
            (inEigenbasis S (diagonal (fun s => (e s : ℂ))+R)).IsDiag ∧
            ‖(S : Op L)-1‖ ≤ 4*2^F.card*v/(g-2*η-ε) := by
  obtain ⟨P,_,E,rem,sep,_,_,_⟩ := hbox.repair_second_islands hg hδ hγ hJ hrepair
  refine ⟨P,E,rem,?_⟩
  intro e F hF localE R hs hh v ε hv hpos hsmall hcompare
  apply localE.rotate c b hF hs hh hpos hv hsmall
  intro s t hne out frozen
  have different : WeakLink.blockRes c b s ≠ WeakLink.blockRes c b t := by
    intro he
    apply hne
    funext j
    by_cases hj : j ∈ F
    · obtain ⟨a,x,rfl⟩ := WeakLink.exists_embedding_eq c j
      have h := (Finset.mem_filter.mp (hF hj)).2
      rw [c.index_embedding] at h
      subst a
      exact congrFun he x
    · exact out j hj
  have bound := hcompare s t hne out frozen
  have triangle := abs_sub_le (E (WeakLink.blockRes c b s)-E (WeakLink.blockRes c b t)) (e s-e t) 0
  simp only [sub_zero] at triangle
  linarith [sep _ _ different]

end BoundedMBL
