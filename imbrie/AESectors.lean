import imbrie.ConnectorGradedProfileTail
import imbrie.ext.bounded_mbl.FirstSweep
import imbrie.ABInvariants

/-! A pre-birth word has one flip mask throughout all the regular operations.
An entrywise inverse multiplier therefore costs its scalar supremum, uniformly in L. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.AE.Sectors
open CrowdedRun RecordStage RecordStage.Words GraphRotation
variable {d : Setup} {L : ℕ}

def Sector (a : Config L) (X : Op L) : Prop := ∃ f : Config L → ℝ, X = op a f
def Single (u : Disorder) (x : Word d.o L) := ∃ a, Sector a (x.data.expr u)

theorem zero (a : Config L) : Sector a (0 : Op L) :=
  ⟨0,by ext s t; simp [op]⟩

theorem scalar (a : Config L) (X : Op L) (h : Sector a X) (c : ℝ) :
    Sector a ((c : ℂ) • X) := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨fun s => c*f s,?_⟩
  ext s t
  by_cases eq : t=s+a <;> simp [op,eq]

theorem sub (a : Config L) {X Y : Op L} (x : Sector a X) (y : Sector a Y) :
    Sector a (X-Y) := by
  obtain ⟨f,rfl⟩ := x
  obtain ⟨g,rfl⟩ := y
  refine ⟨fun s => f s-g s,?_⟩
  ext s t
  by_cases eq : t=s+a <;> simp [op,eq]

theorem diag (a : Config L) (X : Op L) (x : Sector a X) : Sector a (diagonal X.diag) := by
  obtain ⟨f,rfl⟩ := x
  by_cases z : a = 0
  · subst a
    refine ⟨f,?_⟩
    ext s t; by_cases eq : s=t <;> simp [op,eq,Ne.symm]
  · have eq : diagonal (op a f).diag = (0 : Op L) := by
      ext s t
      by_cases h : s=t
      · subst t
        simp [op,z,Matrix.diag_apply]
      · simp [h]
    rw [eq]; exact zero a

theorem comm {a b : Config L} {X Y : Op L} (hx : Sector a X) (hy : Sector b Y) :
    Sector (a+b) (X*Y-Y*X) := by
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨g,rfl⟩ := hy
  rw [op_mul,op_mul,add_comm b a]
  exact sub _ ⟨_,rfl⟩ ⟨_,rfl⟩

theorem raw {a : Config L} (p : Principal L) (u : Disorder) (l r : ℕ) (key : Principal.Key p.Idx)
    (h : Sector a (p.O.expr u)) : Sector a (p.raw l r key u) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun s => p.multiplier u s (s+a) l r key * f s,?_⟩
  ext s t
  by_cases eq : t = s+a <;> simp [Principal.raw,hf,op,eq]

theorem triad {a : Config L} (p : Principal L) (u : Disorder) (l r : ℕ) (key : Principal.Key p.Idx)
    (h : Sector a (p.source.expr u)) : Sector a ((p.triad l r key).expr u) := by
  have v := raw p u l r key (sub a h (diag _ _ h))
  have sv : Sector a (star (p.raw l r key u)) := by
    obtain ⟨f,hf⟩ := v
    exact ⟨_,by rw [hf,ConnectorGraded.Exact.op_star]⟩
  change Sector a ((2:ℂ)⁻¹ • _)
  simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using scalar a _ (sub _ v sv) ((2:ℝ)⁻¹)

theorem capped {a : Config L} (p : Principal L) (u : Disorder) (l r : ℕ) (key : Principal.Key p.Idx)
    (h : Sector a (p.source.expr u)) : Sector a ((p.capped l r key).expr u) := by
  have t := triad p u l r key h
  unfold Principal.capped
  split
  · exact t
  · exact scalar _ _ t _

def rules (d : Setup) (L : ℕ) (u : Disorder) : Rules d L u where
  reg := fun x => ∃ a, Sector a (x.data.expr u)
  generator := fun x => ∃ a, Sector a (x.data.expr u)
  pre := fun _ => True
  exposed _ _ _ := ⟨fun x _ => ⟨(x.term u).flip,(x.term u).row,rfl⟩,trivial⟩
  promoted _ h := h
  scaled x c h := by obtain ⟨a,ha⟩ := h; exact ⟨a,scalar _ _ ha c⟩
  attached g x c _ _ _ hg hx := by
    obtain ⟨a,ha⟩ := hg; obtain ⟨b,hb⟩ := hx
    exact ⟨a+b,scalar _ _ (comm ha hb) c⟩
  split _ _ _ _ _ hx := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨⟨a,diag _ _ ha⟩,⟨a,sub a ha (diag _ _ ha)⟩⟩
  shells s β k a x _ hx _ := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨mask,hm⟩ := hx
    exact ⟨mask,triad (Stage.principal s β k a x) u _ _ _ hm⟩

/-- On the realized sample every regular word, stored atom, and structured tail
of the actual controller satisfies the one-mask rule. -/
theorem run (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (rules (Volume.setup p C) L p.ω).Holds (Volume.state (RegularStage.Controller.run p C L k)) := by
  apply RegularStage.Controller.run_holds
  · intro s β j a x hx _ z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨mask,hm⟩ := hx
    exact ⟨mask,capped (Stage.principal s β j a x) p.ω _ _ _ hm⟩
  · refine ⟨?_,?_,trivial⟩ <;> intro x hx <;> obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx <;>
      exact ⟨(v.term p.ω).flip,(v.term p.ω).row,rfl⟩

theorem op_row_le (a : Config L) (f : Config L → ℝ) (s : Config L) :
    |f s| ≤ ‖op a f‖ := by
  simpa [op,Complex.norm_real] using BoundedMBL.entry_le_norm (op a f) s (s+a)

theorem norm_raw (p : Principal L) (u : Disorder) (l r : ℕ) (key : Principal.Key p.Idx)
    (a : Config L) (h : Sector a (p.O.expr u)) (B : ℝ) (hb : 0 ≤ B)
    (bound : ∀ s, |p.multiplier u s (s+a) l r key| ≤ B) :
    ‖p.raw l r key u‖ ≤ B * ‖p.O.expr u‖ := by
  obtain ⟨f,hf⟩ := h
  have eq : p.raw l r key u = op a (fun s => p.multiplier u s (s+a) l r key * f s) := by
    ext s t
    by_cases et : t=s+a <;> simp [Principal.raw,hf,op,et]
  rw [eq,hf]
  exact ConnectorGraded.TailBound.op_norm_le _ _ (fun s => (abs_mul ..).le.trans
    (mul_le_mul (bound s) (op_row_le _ _ _) (abs_nonneg _) hb))

theorem norm_skewPart (X : Op L) : ‖Principal.skewPart X‖ ≤ ‖X‖ := by
  unfold Principal.skewPart
  rw [norm_smul]
  have h := norm_sub_le X (star X)
  rw [norm_star] at h
  norm_num
  linarith

/-- A dimension-free multiplier estimate for an actual selected reference inverse. -/
theorem shell_norm (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (x : Word p.o L) (hx : x ∈ (Volume.state (RegularStage.Controller.run p C L k)).regular) :
    let s := Volume.state (RegularStage.Controller.run p C L k)
    let q := Stage.principal s p.β k (p.scale k) x
    ∃ mask : Config L, ∀ l r (key : Principal.Key q.Idx),
      ‖(q.triad l r key).expr p.ω‖ ≤
        (Finset.univ.sup' Finset.univ_nonempty (fun v => |q.multiplier p.ω v (v+mask) l r key|)) *
          ‖q.O.expr p.ω‖ := by
  intro s q
  obtain ⟨a,h⟩ := (run p C L k).1 x hx
  refine ⟨a,fun l r key => (norm_skewPart _).trans ?_⟩
  apply norm_raw q p.ω l r key a (sub a h (diag _ _ h))
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun v => |q.multiplier p.ω v (v+a) l r key|) (Finset.mem_univ (0 : Config L)))
  · intro v; exact Finset.le_sup' (fun y => |q.multiplier p.ω y (y+a) l r key|) (Finset.mem_univ v)

end ImbrieModel.AE.Sectors
