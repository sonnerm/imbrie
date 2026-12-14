import imbrie.PXRunT6

/-! # PX · the run of a sample with no transverse field (sanity instance, operator part)

If every ordinary record of `X` has operator `0` and there is no pending record, then every
shell generator `Â_t` vanishes, every residual `R_g` vanishes, the weak pass has **no seed**,
every word operator vanishes, and the trivial strong step is a strong step that clears and
satisfies `FlagOk`; its output has the same two properties. Starting from `init` with zero
transverse field (`flipTerm = 0`), this gives a `Run` (`zeroRun`) on any `L`, with
`trivialStep` at every clock.

Why nothing better without a real strong step (see `PXRun_notes.md`, item 6): with
`trivialStep` the pending stock of the intermediate state is never assigned, so `Clears` holds
exactly when the weak pass has **no seed** (and there was no old pending record); hence a run
with trivial steps only is the same as a run whose weak passes never seed. At clock `0` every
initial record is selected (`a_0 = 1`); its residual is `R_g = g^off + [Â_g, D]` (short) or
`F_g` (long). No seed means exact cancellation `g^off = -[Â_g, D]` at every selected record of
every clock (no cutoff loss in `f_δ`, no cap in W7, no truncation of the shells). We prove this
only when every record is `0` (zero transverse field); for any other sample it is an open
exactness statement, so the first nontrivial run needs a strong step that assigns the seeds
(a birth instance). -/

noncomputable section
open scoped Classical
open Finset

namespace PX

open MBL ImbrieModel

namespace Zero

variable {L : ℕ} (P : Params)

theorem ofScalar_zero {n : ℕ} {σ : Type*} (s : PV.Cfg n σ → PV.Cfg n σ → ℝ) :
    PV.ofScalar s (0 : PV.Mat n σ) = 0 := by
  funext u v; simp [PV.ofScalar]

theorem pv_zero {ι : Type} [Fintype ι] {n : ℕ} {σ : Type*} (F : PV.Frame n σ ι) (f : ℝ → ℝ)
    (t : ShellIx ι) : t.pv F f (0 : PV.Mat n σ) = 0 := by
  cases t <;> exact ofScalar_zero _

theorem lift_zero (Pt : Partition L) : Transfer.lift Pt (0 : Op L) = 0 := by
  funext c c'; simp [Transfer.lift]

theorem pull_zero (Pt : Partition L) : Transfer.pull Pt (0 : Transfer.Mat Pt) = 0 := by
  funext u v; simp [Transfer.pull]

/-- A state whose ordinary records are all zero and which has no pending record. -/
def Null (X : State L) : Prop := (∀ i, (X.ord.entry i).op = 0) ∧ IsEmpty X.pend.idx

variable {P}

theorem goff_zero {X : State L} {i : X.ord.idx} (h : (X.ord.entry i).op = 0) :
    Weak.goff X i = 0 := by
  unfold Weak.goff Weak.gd pinch
  rw [h]; ext s t; simp

theorem A_zero {X : State L} {i : X.ord.idx} (h : (X.ord.entry i).op = 0) (t : ShellIx X.aIdx) :
    Weak.A P X i t = 0 := by
  unfold Weak.A
  rw [goff_zero h, lift_zero, pv_zero, pull_zero]
  unfold antisym; simp

theorem Ahat_zero {X : State L} (hX : Null X) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.Ahat P X i t = 0 := by
  unfold Weak.Ahat; rw [A_zero (hX.1 i), smul_zero]

theorem R_zero {X : State L} (hX : Null X) (i : X.ord.idx) : Weak.R P X i = 0 := by
  unfold Weak.R
  split_ifs
  · exact hX.1 i
  · have : Weak.Aghat P X i = 0 := by
      unfold Weak.Aghat; exact sum_eq_zero fun t _ => Ahat_zero hX i t
    rw [goff_zero (hX.1 i), this]; unfold comm; simp

/-- **No seed**: the weak pass on a null state produces no pending record. -/
theorem seeds_empty {X : State L} (hX : Null X) : Weak.seeds P X = ∅ := by
  unfold Weak.seeds
  exact filter_false_of_mem fun i _ h => h (R_zero hX i)

theorem nest_zero {X : State L} (hX : Null X) {m : ℕ} (F₀ : Op L)
    (w : Fin m → Weak.AccIx P X) (hm : 1 ≤ m) : Weak.nest P X F₀ w = 0 := by
  unfold Weak.nest
  have key : ∀ (l : List (Weak.AccIx P X)) (Y : Op L), l ≠ [] →
      l.foldl (fun Y t => comm (Weak.Ahat P X t.1.1 t.1.2) Y) Y = 0 := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a l ih =>
      intro Y _
      rw [List.foldl_cons, Ahat_zero hX]
      have h0 : comm (0 : Op L) Y = 0 := by unfold comm; simp
      rw [h0]
      rcases l with _ | ⟨b, l⟩
      · rfl
      · exact ih 0 (List.cons_ne_nil _ _)
  apply key
  intro h
  have := congrArg List.length h
  rw [List.length_ofFn] at this
  simp at this; omega

/-- The intermediate state of a null state: zero records, pending stock empty. -/
theorem inter_null {X : State L} (hX : Null X) :
    (∀ i, ((Weak.out P X).st.ord.entry i).op = 0) ∧ IsEmpty (Weak.out P X).st.pend.idx := by
  refine ⟨?_, ?_⟩
  · rintro (i | w)
    · exact hX.1 i.1
    · show ((Weak.coef P X w.2.1.1 w.1 : ℝ) : ℂ) • Weak.nest P X _ w.2.1.2 = 0
      rw [nest_zero hX _ _ w.2.2.1, smul_zero]
  · have : IsEmpty {i // i ∈ Weak.seeds P X} := by
      rw [seeds_empty hX]; exact ⟨fun i => absurd i.2 (Finset.notMem_empty _)⟩
    have := hX.2
    exact instIsEmptySum

theorem trivial_isStrong_null {X : State L} (hX : Null X) :
    IsStrong (trivialStep (Weak.out P X)) :=
  trivial_isStrong _ (Weak.wordSeed_none P X (seeds_empty hX))

theorem trivial_clears_null {X : State L} (hX : Null X) :
    (trivialStep (Weak.out P X)).Clears := fun q => ((inter_null hX).2.false q).elim

theorem out_null {X : State L} (hX : Null X) : Null (trivialStep (Weak.out P X)).out := by
  refine ⟨fun i => ?_, ?_⟩
  · show (trivialStep (Weak.out P X)).Tall * ((Weak.out P X).st.ord.entry i).op *
        star ((trivialStep (Weak.out P X)).Tall : Op L) = 0
    rw [(inter_null hX).1 i, mul_zero, zero_mul]
  · have := (inter_null (P := P) hX).2
    show IsEmpty {q // (trivialStep (Weak.out P X)).asgQ q = none}
    infer_instance

theorem init_null (ω : Disorder) (o : ℤ) (plus : Config L)
    (hω : ∀ z, transverse ω z = 0) : Null (init P ω o L plus) := by
  refine ⟨fun i => ?_, inferInstanceAs (IsEmpty Empty)⟩
  show flipTerm P.γ ω o (i : Fin L) = 0
  unfold flipTerm; rw [hω]; simp

end Zero

variable {L : ℕ}

/-- The states of the zero-transverse run: `init`, then weak pass and trivial step. -/
def zeroSt (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) : ℕ → State L
  | 0 => init P ω o L plus
  | k + 1 => (trivialStep (Weak.out P (zeroSt P ω o L plus k))).out

theorem zeroSt_null (P : Params) (ω : Disorder) (o : ℤ) (plus : Config L)
    (hω : ∀ z, transverse ω z = 0) : ∀ k, Zero.Null (zeroSt P ω o L plus k)
  | 0 => Zero.init_null ω o plus hω
  | k + 1 => Zero.out_null (zeroSt_null P ω o plus hω k)

/-- **The zero-transverse run**: trivial strong step at every clock. -/
def zeroRun (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L)
    (hω : ∀ z, transverse ω z = 0) : Run P ω o L where
  plus := plus
  st := zeroSt P ω o L plus
  step k := trivialStep (Weak.out P (zeroSt P ω o L plus k))
  init := rfl
  next _ := rfl
  strong k := Zero.trivial_isStrong_null (zeroSt_null P ω o plus hω k)
  clears k := Zero.trivial_clears_null (zeroSt_null P ω o plus hω k)

/-- (J1) along the zero run (needed for `FlagOk` of the trivial steps). -/
theorem zeroRun_j1 (P : Params) (ω : Disorder) (o : ℤ) (plus : Config L)
    (hω : ∀ z, transverse ω z = 0) (k : ℕ) : J1 ((zeroRun P ω o L plus hω).st k) := by
  induction k with
  | zero =>
    refine ⟨fun c j _ Q => Commute.one_right _, fun c _ => ⟨card_cell_single c, rfl⟩⟩
  | succ k ih =>
    have h1 : J1 (Weak.out P ((zeroRun P ω o L plus hω).st k)).st := ⟨ih.gate, ih.single⟩
    exact strong_j1' _ h1 ((zeroRun P ω o L plus hω).strong k) (trivial_flagOk _ h1)

theorem zeroRun_flagOk (P : Params) (ω : Disorder) (o : ℤ) (plus : Config L)
    (hω : ∀ z, transverse ω z = 0) (k : ℕ) : FlagOk ((zeroRun P ω o L plus hω).step k) :=
  trivial_flagOk _ ⟨(zeroRun_j1 P ω o plus hω k).gate, (zeroRun_j1 P ω o plus hω k).single⟩

end PX
