import imbrie.CrowdedLocal

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.CrowdedRun.Series
open RecordStage.Words
open Birth.Records (Clock)
open BoundedMBL.Interaction (ad)
open GraphRotation.ConnectorGraded.Exact (bch_defect defectSum)
variable {L : ℕ} {o : ℤ}

theorem append (ω : Disorder) (xs ys : List (Word o L)) :
    total ω (xs++ys) = total ω xs + total ω ys := by simp [total]

def next (gs xs : List (Word o L)) (m : ℕ) (t : Clock) :=
  gs.flatMap fun g => attach g xs (1/(m:ℝ)) (2/(m:ℝ)) t

theorem next_total (ω : Disorder) (gs xs : List (Word o L)) (m : ℕ) (t : Clock) :
    total ω (next gs xs m t) = (1/(m:ℂ)) • ad (total ω gs) (total ω xs) := by
  induction gs with
  | nil => simp [next,total,BoundedMBL.Interaction.ad_apply]
  | cons g gs ih =>
    change total ω (attach g xs _ _ t ++ next gs xs m t) = _
    rw [append,attach_exact,ih]
    change _ = _ • ad (g.data.expr ω+total ω gs) (total ω xs)
    simp [BoundedMBL.Interaction.ad_apply,add_mul,mul_add,smul_add,smul_sub]
    abel

def layer (gs xs : List (Word o L)) (t : Clock) : ℕ → List (Word o L)
  | 0 => xs
  | m+1 => next gs (layer gs xs t m) (m+1) t

theorem layer_total (ω : Disorder) (gs xs : List (Word o L)) (t : Clock) (m : ℕ) :
    total ω (layer gs xs t m) = (m.factorial : ℂ)⁻¹ • (ad (total ω gs)^m) (total ω xs) := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    rw [layer,next_total,ih,map_smul,smul_smul,pow_succ',Nat.factorial_succ]
    push_cast
    simp [one_div,mul_comm]

def scale (c : ℝ) (v : Word o L) : Word o L where
  data := {v.data with expr := fun ω => (c:ℂ) • v.data.expr ω, weight := |c| * v.data.weight}
  support ω i hi P := (v.support ω i hi P).smul_right _

theorem scale_sum (ω : Disorder) (c : ℝ) (xs : List (Word o L)) :
    total ω (xs.map (scale c)) = (c:ℂ) • total ω xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change _ + total ω (xs.map _) = _ • (x.data.expr ω + total ω xs)
    rw [ih,smul_add]; rfl

def correction (gs off ordinary : List (Word o L)) (t : Clock) (m : ℕ) :=
  ((layer gs off t (m+1)).map (scale ((m+1 : ℕ)/((m+2:ℕ):ℝ)))) ++ layer gs ordinary t (m+1)

theorem converges (ω : Disorder) (gs off ordinary : List (Word o L)) (t : Clock) (E : Op L) :
    let A := total ω gs
    let O := total ω off
    let T := total ω ordinary
    HasSum (fun m => total ω (correction gs off ordinary t m))
      (BlockStage.act A (E+O+T) - (E+T) - defectSum A (ad A E+O)) := by
  intro A O T
  apply (bch_defect A E O T).congr_fun
  intro m
  rw [correction,append,scale_sum,layer_total,layer_total,smul_smul]
  congr 2
  rw [show (m+2).factorial = (m+2)*(m+1).factorial from Nat.factorial_succ _]
  push_cast
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem layer_floor (gs xs : List (Word o L)) (t : Clock) (g a m : ℕ)
    (hg : ∀ v ∈ gs, g ≤ v.data.paid) (hx : ∀ x ∈ xs, a ≤ x.data.paid) :
    ∀ x ∈ layer gs xs t m, a+m*g ≤ x.data.paid := by
  induction m with
  | zero => simpa [layer] using hx
  | succ m ih =>
    intro v hv
    obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hv
    split at hv
    · obtain rfl := List.mem_singleton.mp hv
      have := hg y hy
      have := ih x hx
      change _ ≤ y.data.paid+x.data.paid
      rw [Nat.succ_mul]; omega
    · contradiction

end ImbrieModel.CrowdedRun.Series
