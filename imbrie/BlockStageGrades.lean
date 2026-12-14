import imbrie.BlockStageRun

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open BoundedMBL.Interaction (ad)
open GraphRotation.ConnectorGraded.Exact (defectSum)
variable {L N : ℕ}

private theorem old_layer (gs : List (Prefix.Generator L)) (xs : List (Prefix.Regular L))
    (a : ℕ) (hx : ∀ x ∈ xs, a ≤ x.degree) (k : ℕ) :
    ∀ x ∈ Prefix.layer gs xs k, a ≤ x.degree := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    intro x hm
    obtain ⟨g,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hm
    split at hm
    · obtain rfl := List.mem_singleton.mp hm
      change a ≤ g.degree+y.degree
      exact le_trans (ih y hy) (Nat.le_add_left ..)
    · contradiction

theorem reopen_floor (M : ℕ) (t : Prefix.Tail L N) (ok : Indexed t) :
    ∀ x ∈ (reopen M t ok).words, N < x.degree := by
  induction t with
  | zero => simp [reopen]
  | series w above _ =>
    intro x h
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    exact above k x hk
  | add l r ih jh =>
    intro x h
    exact (List.mem_append.mp h).elim (ih ok.1 x) (jh ok.2 x)
  | rotate gs t ih =>
    intro x h
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    exact old_layer gs _ (N+1) (ih ok) k y hy

namespace Stage
def pendingWords (s : Stage L) (x : Word L) (k : ℕ) :=
  weighted (((k+1).factorial : ℂ)⁻¹) (layer s.gs [s.raw x] k)

theorem pending_sum (s : Stage L) (x : Word L) :
    HasSum (fun k => sumWords (s.pendingWords x k)) (s.origin x) := by
  apply (GraphRotation.ConnectorGraded.Exact.defectSum_hasSum s.A (s.raw x).value).congr_fun
  intro k
  rw [pendingWords,weighted_sum,layer_sum]
  simp [sumWords,A]

private theorem gen_grade (s : Stage L) : ∀ g ∈ s.gs, s.paid ≤ g.degree := by
  intro g hg
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  exact le_rfl

theorem origin_grade (s : Stage L) (x : Word L) (k : ℕ) :
    ∀ y ∈ s.pendingWords x k, x.degree+k*s.paid ≤ y.degree := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact layer_grade s.gs [s.raw x] _ x.degree s.gen_grade (by simp [raw]) k z hz

theorem regular_floor (s : Stage L) (room : s.b ≤ s.a+s.paid)
    (floor : ∀ x ∈ s.listed, s.a ≤ x.degree) :
    (∀ x ∈ s.carry, s.b ≤ x.degree) ∧ ∀ k x, x ∈ s.nonlinear k → s.b ≤ x.degree := by
  have hc (x) (hx : x ∈ s.carry) : s.b ≤ x.degree := by
    obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
    simpa [selected,floor x hx] using hn
  have base (x) (hx : x ∈ s.active) := floor x (List.mem_filter.mp hx).1
  refine ⟨hc,?_⟩
  intro k x hx
  have enough (xs : List (Word L)) (h : ∀ y ∈ xs, s.a ≤ y.degree) (z) (hz : z ∈ layer s.gs xs (k+1)) :
      s.b ≤ z.degree := by
    have := layer_grade s.gs xs _ _ s.gen_grade h (k+1) z hz
    rw [Nat.succ_mul] at this
    omega
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    apply enough s.os _ z hz
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact base v hv
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    apply enough (s.ds++s.carry) _ z hz
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact base v hv
    · exact floor x (List.mem_filter.mp hm).1

end Stage

private theorem translate_floor (a : ℕ) (xs : List (Prefix.Regular L)) (h : ∀ x ∈ xs, a ≤ x.degree) (j : ℕ) :
    ∀ x ∈ physicalWords j xs, a ≤ x.degree := by
  induction xs generalizing j with
  | nil => simp [physicalWords]
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h y (by simp)
    · exact ih (fun z hz => h z (by simp [hz])) _ x hx

theorem Sample.second_floor :
    (∀ x ∈ Sample.window.stage.carry, 6 ≤ x.degree) ∧
      ∀ k x, x ∈ Sample.window.stage.nonlinear k → 6 ≤ x.degree := by
  apply Stage.regular_floor
  · change 6 ≤ 4 + max 1 ⌊(9/10 : ℝ)*4⌋₊
    norm_num
  · apply translate_floor
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact RegularRun.Spin.Sample.sample_floor.1 x hm
    · exact reopen_floor _ _ _ x hm

end ImbrieModel.BlockStage
