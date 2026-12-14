import imbrie.PrefixWords

/-! Label dependence of the ordinary promoted denominator at any volume. -/
noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun
open Prefix
open Birth.Geometry (Ival)
variable {L : ℕ}

def bankEnergy (ω : Disorder) (o : ℤ) (ds : List (Regular L)) (s : Config L) : ℝ :=
  bareEnergy ω o s + ((total ds) s s).re

def contribution (y : Regular L) (s : Config L) := (y.value s s).re

theorem contribution_reads (y : Regular L) : Reads y.visit (contribution y) := by
  intro s t h
  by_cases hf : y.flip = 0
  · simp [contribution,Term.value,GraphRotation.op,hf,y.reads s t h]
  · simp [contribution,Term.value,GraphRotation.op,hf]

def touches (x y : Regular L) : Prop := ∃ i, InBuffer y.visit i ∧ x.flip i ≠ 0

def readsPort (ds : List (Regular L)) (x : Regular L) (i : Fin L) : Prop :=
  InBuffer x.visit i ∨ ∃ y ∈ ds, touches x y ∧ InBuffer y.visit i

def difference (ω : Disorder) (o : ℤ) (ds : List (Regular L)) (x : Regular L) (s : Config L) :=
  bankEnergy ω o ds s - bankEnergy ω o ds (s+x.flip)

theorem untouched (x y : Regular L) (h : ¬touches x y) (s : Config L) :
    contribution y s = contribution y (s+x.flip) := by
  apply contribution_reads
  intro i hi
  have hz : x.flip i = 0 := by
    by_contra hn
    exact h ⟨i,hi,hn⟩
  simp [Pi.add_apply,hz]

theorem difference_reads (ω : Disorder) (o : ℤ) (ds : List (Regular L)) (x : Regular L)
    (s t : Config L) (h : ∀ i, readsPort ds x i → s i = t i) :
    difference ω o ds x s = difference ω o ds x t := by
  induction ds with
  | nil =>
    have e := gap_reads ω o x s t (fun i hi => h i (Or.inl hi))
    simpa [difference,bankEnergy,gap] using e
  | cons y ys ih =>
    have tail := ih fun i hi => h i (hi.elim Or.inl (fun ⟨z,hz,ht,hb⟩ =>
      Or.inr ⟨z,List.mem_cons_of_mem _ hz,ht,hb⟩))
    have atom : contribution y s - contribution y (s+x.flip) =
        contribution y t - contribution y (t+x.flip) := by
      by_cases ht : touches x y
      · have eq (i) (hi : InBuffer y.visit i) := h i (Or.inr ⟨y,List.mem_cons_self,ht,hi⟩)
        rw [contribution_reads y s t eq,contribution_reads y (s+x.flip) (t+x.flip)
          (fun i hi => by simp [Pi.add_apply,eq i hi])]
      · rw [untouched x y ht s,untouched x y ht t]
        simp
    simp only [difference,bankEnergy,total_cons,Matrix.add_apply,Complex.add_re] at *
    unfold contribution at atom
    linarith

def plusReset (keep : Fin L → Prop) (s : Config L) : Config L := fun i => if keep i then s i else 0

def resetRow (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (keep : Fin L → Prop) (s : Config L) :=
  let u := plusReset keep s
  χ.fδ r (difference ω o ds x u) * x.row u

theorem reset_reads (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (keep : Fin L → Prop) (s t : Config L)
    (h : ∀ i, keep i → readsPort ds x i → s i = t i) :
    resetRow χ r ω o ds x keep s = resetRow χ r ω o ds x keep t := by
  have eq (i) (hi : readsPort ds x i) : plusReset keep s i = plusReset keep t i := by
    by_cases hk : keep i
    · simp [plusReset,hk,h i hk hi]
    · simp [plusReset,hk]
  exact congrArg₂ (· * ·) (congrArg (χ.fδ r) (difference_reads _ _ _ _ _ _ eq))
    (x.reads _ _ (fun i hi => eq i (Or.inl hi)))

theorem reset_full (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (keep : Fin L → Prop) (s : Config L)
    (h : ∀ i, readsPort ds x i → keep i) :
    resetRow χ r ω o ds x keep s = χ.fδ r (difference ω o ds x s) * x.row s := by
  have eq (i) (hi : readsPort ds x i) : plusReset keep s i = s i := by simp [plusReset,h i hi]
  exact congrArg₂ (· * ·) (congrArg (χ.fδ r) (difference_reads _ _ _ _ _ _ eq))
    (x.reads _ _ (fun i hi => eq i (Or.inl hi)))

end ImbrieModel.ScaleRun
