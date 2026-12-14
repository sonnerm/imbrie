import imbrie.DisjointBoxes

/-! # Exact disorder coordinates of a signed physical box -/

noncomputable section
open MeasureTheory

namespace ImbrieModel.StretchedBoxCoords

private def read (ω : Disorder) (p : ℤ × Fin 3) : ℝ :=
  if p.2 = 0 then field ω p.1 else if p.2 = 1 then transverse ω p.1 else bond ω p.1

theorem measurePreserving_addresses (P : DisorderLaw) {ι : Type*} [Fintype ι]
    (a : ι → ℤ × Fin 3) (inj : Function.Injective a) :
    MeasurePreserving (fun ω i => read ω (a i)) (law P) (Measure.pi fun i => P.marginal (a i)) := by
  let τ (i : ι) : Fin 3 × ℤ := ((a i).2,(a i).1)
  have injτ : Function.Injective τ := fun i j h => inj (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  let μ := Measure.infinitePi (fun q : Fin 3 × ℤ => P.marginal (q.2,q.1))
  have project : MeasurePreserving (fun w : FlatDisorder => fun i => w (τ i)) μ
      (Measure.pi fun i => P.marginal (a i)) := by
    refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
    unfold μ
    rw [Measure.map_infinitePi_infinitePi_of_inj injτ, Measure.infinitePi_eq_pi]
  have factor : (fun w : FlatDisorder => fun i => w (τ i)) =
      (fun ω i => read ω (a i)) ∘ unfoldChannels := by
    funext w i
    rcases ha : a i with ⟨x,k⟩
    fin_cases k <;> simp [τ, ha, read, unfoldChannels, field, transverse, bond]
  have hm : Measurable (fun (ω : Disorder) i => read ω (a i)) := by
    apply Measurable.of_eval
    intro i
    rcases a i with ⟨x,k⟩
    fin_cases k <;> simp [read, field, transverse, bond] <;> fun_prop
  refine ⟨hm, ?_⟩
  have pres := measurePreserving_unfoldChannels P
  rw [← pres.map_eq, Measure.map_map hm pres.measurable, ← factor]
  exact project.map_eq

end ImbrieModel.StretchedBoxCoords
