import imbrie.ext.bounded_rg.JacobiMass
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Range selection and convergence of a repeated pair-rotation RG

At each nonterminal stage seek the shortest interval supporting a single-mask
gate that removes at least half of the largest current mask mass. A whole-chain
pair gate always passes. This gives a finite-volume termination criterion at
every accuracy, including after an arbitrary previous frame. -/

open MBL MBL.Imbrie MBL.LightCone Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL

variable {L : ℕ}

def peakMask (H : Op L) : Config L :=
  (Finset.exists_max_image Finset.univ (pairedMass · H) Finset.univ_nonempty).choose

theorem le_peak (H : Op L) (d : Config L) : pairedMass d H ≤ pairedMass (peakMask H) H :=
  (Finset.exists_max_image Finset.univ (pairedMass · H) Finset.univ_nonempty).choose_spec.2 d (Finset.mem_univ d)

theorem peak_nonneg (H : Op L) : 0 ≤ pairedMass (peakMask H) H := by
  rw [← offMass_pinch]
  exact offMass_nonneg _

/-- A geometric interval of physical sites. The empty interval supports the
identity and covers the stationary and zero-site cases. -/
def Interval (W : Finset (Fin L)) : Prop :=
  ∀ i ∈ W, ∀ k ∈ W, ∀ j, i ≤ j → j ≤ k → j ∈ W

structure Gate (L : ℕ) where
  mask : Config L
  window : Finset (Fin L)
  rotation : unitaryGroup (Config L) ℂ
  interval : Interval window
  paired : Paired mask rotation
  localized : MFI.SupportedOn window (rotation : Op L)

def Passes (H : Op L) (G : Gate L) : Prop :=
  offMass (inEigenbasis G.rotation H) ≤ offMass H - pairedMass (peakMask H) H / 2

private def idle : Gate L where
  mask := 0
  window := ∅
  rotation := 1
  interval := by simp [Interval]
  paired := by
    intro s t ne
    exact Matrix.one_apply_ne (fun eq => ne (congrArg _ eq))
  localized := fun _ _ _ => Commute.one_right _

private theorem passes_somewhere (H : Op L) (herm : H.IsHermitian) :
    ∃ m : ℕ, ∃ G : Gate L, G.window.card=m ∧ Passes H G := by
  obtain ⟨U,pair,exactD⟩ := exists_exact_pair_gate (peakMask H) H herm
  let G : Gate L := ⟨peakMask H,Finset.univ,U,by simp [Interval],pair,by simp [MFI.SupportedOn]⟩
  refine ⟨_,G,rfl,?_⟩
  change offMass (inEigenbasis U H) ≤ _
  rw [descent_identity _ U pair,exactD]
  linarith [peak_nonneg H]

private def admissible (H : Op L) (d : Config L) (W : Finset (Fin L)) : Set (Op L) :=
  {X | X ∈ unitaryGroup (Config L) ℂ ∧ Paired d X ∧ MFI.SupportedOn W X ∧
    offMass (X*H*star X) ≤ offMass H - pairedMass (peakMask H) H/2}

private theorem compact_admissible (H : Op L) (d : Config L) (W : Finset (Fin L)) :
    IsCompact (admissible H d W) := by
  have p : IsClosed {X : Op L | Paired d X} := by
    simp only [Paired,Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_id (X := Op L)).matrix_elem s t) continuous_const
  have s : IsClosed {X : Op L | MFI.SupportedOn W X} := by
    simp only [MFI.SupportedOn,Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have t : IsClosed {X : Op L | offMass (X*H*star X) ≤ offMass H-pairedMass (peakMask H) H/2} :=
    isClosed_le (continuous_offMass.comp (by fun_prop)) continuous_const
  apply (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset (isClosed_unitary.inter (p.inter (s.inter t)))
  intro X hX
  simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨X,hX.1⟩ : unitary (Op L))).le

private theorem best_at_width (H : Op L) (m : ℕ) (ex : ∃ G : Gate L, G.window.card=m ∧ Passes H G) :
    ∃ G : Gate L, G.window.card=m ∧ Passes H G ∧
      ∀ T : Gate L, T.window.card=m → Passes H T → ‖(G.rotation:Op L)-1‖ ≤ ‖(T.rotation:Op L)-1‖ := by
  classical
  let I := {p : Config L × Finset (Fin L) // p.2.card=m ∧ Interval p.2}
  let S := ⋃ p : I, admissible H p.1.1 p.1.2
  have compact : IsCompact S := isCompact_iUnion fun p => compact_admissible H p.1.1 p.1.2
  have mem (G : Gate L) (w : G.window.card=m) (pass : Passes H G) : (G.rotation:Op L) ∈ S :=
    Set.mem_iUnion.mpr ⟨⟨(G.mask,G.window),w,G.interval⟩,G.rotation.prop,G.paired,G.localized,pass⟩
  obtain ⟨G,w,test⟩ := ex
  obtain ⟨X,hX,minimum⟩ := compact.exists_isMinOn (f := fun X : Op L => ‖X-1‖)
    ⟨G.rotation,mem G w test⟩ (by fun_prop)
  obtain ⟨p,unit,pair,localX,pass⟩ := Set.mem_iUnion.mp hX
  exact ⟨⟨p.1.1,p.1.2,⟨X,unit⟩,p.2.2,pair,localX⟩,p.2.1,pass,fun T w h => minimum (mem T w h)⟩

open Classical in
/-- The minimum is taken over support of the entire gate, including any
spectator spins controlling the choice of two-by-two rotations. Among equally
short passing gates, minimize operator-norm distance to the identity. -/
def nextGate (H : Op L) (herm : H.IsHermitian) : Gate L :=
  if offMass H=0 then idle else (best_at_width H _ (Nat.find_spec (passes_somewhere H herm))).choose

theorem nextGate_passes (H : Op L) (herm : H.IsHermitian) : Passes H (nextGate H herm) := by
  classical
  by_cases z : offMass H=0
  · have le : pairedMass (peakMask H) H ≤ offMass H := by
      rw [← sum_pairedMass H]
      exact Finset.single_le_sum (fun d _ => (offMass_pinch d H) ▸ offMass_nonneg _) (Finset.mem_univ _)
    simp [nextGate,z,Passes,idle,inEigenbasis]
    linarith
  · simpa only [nextGate,z,ite_false] using (best_at_width H _ (Nat.find_spec (passes_somewhere H herm))).choose_spec.2.1

theorem nextGate_shortest (H : Op L) (herm : H.IsHermitian) (G : Gate L) (test : Passes H G) :
    (nextGate H herm).window.card ≤ G.window.card := by
  classical
  by_cases z : offMass H=0
  · simp [nextGate,z,idle]
  · simp only [nextGate,z,ite_false,(best_at_width H _ (Nat.find_spec (passes_somewhere H herm))).choose_spec.1]
    exact Nat.find_min' (passes_somewhere H herm) ⟨G,rfl,test⟩

/-- A weak rotation passing at the minimum width certifies a strength bound
for the rotation the iteration actually selects. -/
theorem nextGate_nearest (H : Op L) (herm : H.IsHermitian) (T : Gate L)
    (width : T.window.card=(nextGate H herm).window.card) (pass : Passes H T) :
    ‖((nextGate H herm).rotation : Op L)-1‖ ≤ ‖(T.rotation : Op L)-1‖ := by
  classical
  by_cases z : offMass H=0
  · simp [nextGate,z,idle]
  let pick := best_at_width H _ (Nat.find_spec (passes_somewhere H herm))
  have eq : nextGate H herm=pick.choose := by simp [nextGate,z]
  rw [eq] at width ⊢
  exact pick.choose_spec.2.2 T (width.trans pick.choose_spec.1) pass

/-- The dimension enters only in turning mask descent into a worst-case
global convergence rate. -/
def rate (L : ℕ) : ℝ := 1 - 1/(2*2^L)

theorem rate_mem (L : ℕ) : 0 ≤ rate L ∧ rate L < 1 := by
  have h : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  unfold rate
  constructor
  · apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  · exact sub_lt_self _ (by positivity)

theorem nextGate_contraction (H : Op L) (herm : H.IsHermitian) :
    offMass (inEigenbasis (nextGate H herm).rotation H) ≤ rate L * offMass H := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun (d : Config L) _ => le_peak H d
  rw [sum_pairedMass] at bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at bound
  have half : offMass H / (2*2^L) ≤ pairedMass (peakMask H) H/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [bound])
  apply (nextGate_passes H herm).trans
  unfold rate
  rw [sub_mul,one_mul]
  linarith only [half,show 1/(2*2^L)*offMass H = offMass H/(2*2^L) by ring]

/-- Accumulated frame. The run may start at the identity or a previous sweep. -/
def frames (H : Op L) (herm : H.IsHermitian) (start : unitaryGroup (Config L) ℂ) :
    ℕ → unitaryGroup (Config L) ℂ
  | 0 => start
  | n+1 =>
    let U := frames H herm start n
    (nextGate (inEigenbasis U H) (isHermitian_inEigenbasis herm)).rotation * U

theorem mass_after (H : Op L) (herm : H.IsHermitian) (U : unitaryGroup (Config L) ℂ) (n : ℕ) :
    offMass (inEigenbasis (frames H herm U n) H) ≤ rate L^n * offMass (inEigenbasis U H) := by
  induction n with
  | zero => simp [frames]
  | succ n ih =>
    let K := inEigenbasis (frames H herm U n) H
    let G := nextGate K (isHermitian_inEigenbasis herm)
    have eq : inEigenbasis (frames H herm U (n+1)) H = inEigenbasis G.rotation K := by
      simp only [frames,G,K,inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [eq,pow_succ']
    exact (nextGate_contraction K _).trans ((mul_le_mul_of_nonneg_left ih (rate_mem L).1).trans_eq (mul_assoc ..).symm)

/-- Cumulative peak mass over an arbitrary number of revisits. The same
initial off-diagonal budget pays for every occurrence of a regenerated mask. -/
theorem cumulative_peak (H : Op L) (herm : H.IsHermitian) (U : unitaryGroup (Config L) ℂ) (n : ℕ) :
    let K := fun j => inEigenbasis (frames H herm U j) H
    (∑ j ∈ Finset.range n, pairedMass (peakMask (K j)) (K j)) + 2*offMass (K n) ≤
      2*offMass (inEigenbasis U H) := by
  intro K
  induction n with
  | zero => simp [K,frames]
  | succ n ih =>
    let G := nextGate (K n) (isHermitian_inEigenbasis herm)
    have eq : K (n+1)=inEigenbasis G.rotation (K n) := by
      simp only [K,frames,G,inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    have h := nextGate_passes (K n) (isHermitian_inEigenbasis herm)
    change offMass (inEigenbasis G.rotation (K n)) ≤ _ at h
    rw [Finset.sum_range_succ,eq]
    linarith

/-- At fixed volume an exact diagonalizer is a cluster point of the common
frames, including for repeated eigenvalues. The subsequence can depend on H. -/
theorem exact_cluster (H : Op L) (herm : H.IsHermitian) (U : unitaryGroup (Config L) ℂ) :
    ∃ V : unitaryGroup (Config L) ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (frames H herm U (φ n) : Op L)) atTop (𝓝 (V : Op L)) ∧
      (inEigenbasis V H).IsDiag := by
  let F := frames H herm U
  obtain ⟨v,_,φ,hφ,lim⟩ := (isCompact_closedBall (0 : Op L) 1).tendsto_subseq
    (x := fun n => (F n : Op L)) (fun n => by simp [Metric.mem_closedBall])
  have hv := isClosed_unitary.mem_of_tendsto lim (Eventually.of_forall fun n => (F (φ n)).prop)
  let V : unitaryGroup (Config L) ℂ := ⟨v,hv⟩
  change Tendsto (fun n => (F (φ n) : Op L)) atTop (𝓝 (V : Op L)) at lim
  refine ⟨V,φ,hφ,lim,?_⟩
  have opLim : Tendsto (fun n => inEigenbasis (F (φ n)) H) atTop (𝓝 (inEigenbasis V H)) :=
    (lim.mul (tendsto_const_nhds (x := H))).mul lim.star
  have decay : Tendsto (fun n => rate L^(φ n)*offMass (inEigenbasis U H)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_mem L).1 (rate_mem L).2).comp
      hφ.tendsto_atTop).mul_const (offMass (inEigenbasis U H))
  intro s t ne
  have entryLim : Tendsto (fun n => Complex.normSq (inEigenbasis (F (φ n)) H s t)) atTop
      (𝓝 (Complex.normSq (inEigenbasis V H s t))) :=
    Complex.continuous_normSq.continuousAt.tendsto.comp ((continuous_apply_apply s t).continuousAt.tendsto.comp opLim)
  have bound (n : ℕ) := (offEntry_le (inEigenbasis (F (φ n)) H) s t).trans (mass_after H herm U (φ n))
  have zero := le_of_tendsto_of_tendsto' entryLim decay (fun n => by simpa [offEntry,ne] using bound n)
  exact Complex.normSq_eq_zero.mp (le_antisymm zero (Complex.normSq_nonneg _))

end BoundedRG.Jacobi
