import imbrie.FCPass
import imbrie.I1WTRun

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL PX

variable {L : ℕ}

/- These vanishing identities were previously in QRCLS2. -/
variable {n : ℕ} {σ ι : Type}

theorem ofScalar_eq_zero {s : PV.Cfg n σ → PV.Cfg n σ → ℝ} (hs : ∀ u v, s u v = 0) (W : PV.Mat n σ) :
    PV.ofScalar s W = 0 := by
  ext u v
  simp [PV.ofScalar, hs]


theorem delta_eq_zero (F : PV.Frame n σ ι) {j : ι} (hj : ∀ c, (F.atom j).val c = 0) (l r : ℕ)
    (u v : PV.Cfg n σ) : F.Δ j l r u v = 0 := by
  simp [PV.Frame.Δ, hj]

/-- **A PV shell with a zero-valued connector is zero.** -/
theorem pv_eq_zero_of_conn [Fintype ι] [DecidableEq ι] (F : PV.Frame n σ ι) (f : ℝ → ℝ) (W : PV.Mat n σ) {t : ShellIx ι} {j : ι}
    (hjt : j ∈ t.conns) (hj : ∀ c, (F.atom j).val c = 0) : t.pv F f W = 0 := by
  have hD := delta_eq_zero F hj
  cases t with
  | base => simp [ShellIx.conns] at hjt
  | oneL l j' =>
    simp only [ShellIx.conns, List.mem_singleton] at hjt
    subst hjt
    exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.eI, hD]) W
  | oneR r j' =>
    simp only [ShellIx.conns, List.mem_singleton] at hjt
    subst hjt
    exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.bI, hD]) W
  | mixD l r j' =>
    simp only [ShellIx.conns, List.mem_singleton] at hjt
    subst hjt
    exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.dI, hD]) W
  | mixBC l r j' k' =>
    simp only [ShellIx.conns, List.mem_cons, List.not_mem_nil, or_false] at hjt
    rcases hjt with rfl | rfl
    · exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.bI, hD]) W
    · exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.cI, PV.Frame.eI, hD]) W
  | mixBE l r j' k' =>
    simp only [ShellIx.conns, List.mem_cons, List.not_mem_nil, or_false] at hjt
    rcases hjt with rfl | rfl
    · exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.bI, hD]) W
    · exact ofScalar_eq_zero (fun u v => by simp [PV.Frame.eI, hD]) W


/-- The PV atom of a zero atom has value zero. -/
theorem atomOf_val_zero {P : Partition L} {d : Atom L P.n} (hd : d.op = 0) (c : PV.Cfg P.n (Config L)) :
    (Transfer.atomOf P d).val c = 0 := by
  simp [Transfer.atomOf, hd]

/-- **The rule's shell with a zero connector is zero.** -/
theorem weakA_eq_zero_of_conn (P : Params) (X : State L) (i : X.ord.idx) {t : ShellIx X.aIdx} {j : X.aIdx}
    (hjt : j ∈ t.conns) (hj : (X.atom j).op = 0) : Weak.A P X i t = 0 := by
  have h0 : t.pv (Weak.frame X i) (Weak.fd P X i) (Transfer.lift X.part (Weak.goff X i)) = 0 :=
    pv_eq_zero_of_conn _ _ _ hjt (fun c => atomOf_val_zero hj c)
  unfold Weak.A
  rw [h0]
  ext u v
  simp [antisym, Transfer.pull]

/-- **The completed shell (`shellS`) with a zero connector is zero.** -/
theorem shellS_eq_zero_of_conn (P : Params) (cs : I1WPrim.Units L) (X : State L) (i : X.ord.idx)
    {t : ShellIx X.aIdx} {j : X.aIdx} (hjt : j ∈ t.conns) (hj : (X.atom j).op = 0) :
    I1WPrim.shellS P cs X i t = 0 := by
  unfold I1WPrim.shellS
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [weakA_eq_zero_of_conn P { X with plus := y } i hjt hj, smul_zero]

/-- **The run's capped shell with a zero connector is zero** (primitives `compPrimT`). -/
theorem ahatT_eq_zero_of_conn (par : I1FRun.Params) (P : Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : State L) (i : X.ord.idx) {t : ShellIx X.aIdx} {j : X.aIdx} (hjt : j ∈ t.conns)
    (hj : (X.atom j).op = 0) : I1WPass.Ahat P X (I1WTRun.compPrimT par P F gt X) i t = 0 := by
  unfold I1WPass.Ahat
  show ((I1WPass.cap P X (I1WTRun.compPrimT par P F gt X) i t : ℝ) : ℂ) •
    I1WPrim.shellS P (I1WPrim.coreUnits F gt) X i t = 0
  rw [shellS_eq_zero_of_conn P _ X i hjt hj, smul_zero]

/-- A fold of commutators through a zero generator is zero. -/
theorem foldl_comm_eq_zero {α : Type*} (g : α → Op L) :
    ∀ (l : List α) (Y : Op L), (∃ a ∈ l, g a = 0) →
      l.foldl (fun Y t => PX.comm (g t) Y) Y = 0 := by
  intro l
  induction l with
  | nil => intro Y h; simp at h
  | cons a l ih =>
    intro Y h
    simp only [List.foldl_cons]
    by_cases ha : g a = 0
    · -- from here on the fold stays at zero
      have hz : ∀ (l' : List α), l'.foldl (fun Y t => PX.comm (g t) Y) (0 : Op L) = 0 := by
        intro l'
        induction l' with
        | nil => rfl
        | cons b l' ih' =>
          simp only [List.foldl_cons]
          have : PX.comm (g b) (0 : Op L) = 0 := by simp [PX.comm]
          rw [this, ih']
      have : PX.comm (g a) Y = 0 := by simp [PX.comm, ha]
      rw [this, hz]
    · obtain ⟨b, hb, hgb⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd hgb ha
      · exact ih _ ⟨b, hb', hgb⟩

/-- **A word nest through a zero shell is zero.** -/
theorem nest_eq_zero (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop) {m : ℕ}
    (F₀ : Op L) (w : Fin m → PX.FC.AccIx P X π lng) (k : Fin m)
    (hk : I1WPass.Ahat P X π (w k).1.1 (w k).1.2 = 0) : PX.FC.nest P X π lng F₀ w = 0 := by
  unfold PX.FC.nest
  exact foldl_comm_eq_zero (fun t : PX.FC.AccIx P X π lng => I1WPass.Ahat P X π t.1.1 t.1.2) _ _
    ⟨w k, List.mem_ofFn.2 ⟨k, rfl⟩, hk⟩

end QATests
