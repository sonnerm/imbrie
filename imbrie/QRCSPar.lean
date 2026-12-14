import imbrie.PXStrong

/-! # QRCSPar · the flip-parity lemma (Job P of consultation 7)

Log: `QR_CSPAR_log.md`. The collar-strip leaf `QRCSP.CollarStripPtD` rests, at `t ≥ 3`, on flip
parity (`QR_CSR2_log.md` §4.5–§6): the local atom `gd(w) = pinch (wOp w)` of a word whose shell
flips a site `x` of a birthless singleton cell that no other component touches is `0`.

* `ParAt x b A`: every nonzero entry `A u v` flips the label at `x` iff `b` (definite flip
  parity at `x`). `Config L = Fin L → Fin 2`, so parities add mod 2 under products (`ParAt.mul`).
* **Definition check (Lean).** `Ahat_par`: a capped PV shell `Â_t` of a principal `g` has the
  parity of `g^off`: the six PV shell kinds are entrywise kernels (`PV.ofScalar`), `pull ∘ lift`
  is entrywise, `antisym` and the cap preserve parity. `tall_par`: the strong-step unitary
  `T = ∏ T_{c′}` keeps every site whose cell has gate `1` ((S2): an unchanged cell without a new
  table), so carrying preserves parity (`ParAt.conj`); it cannot act across such a cell.
* **The frozen statement** `pinch_wOp_eq_zero` (one flipping shell; the seed and the other shells'
  principals keep `x`) and its parity form `pinch_wOp_eq_zero_of_par` (an odd total parity).
  Through carrying: `gd_carry_eq_zero`, `gd_carried_word_eq_zero`.
* **Satisfiability witness** `witness`: a concrete one-site state with a word whose hypotheses
  hold and whose operator is nonzero, while its pinch is `0` (`Wit.wOp_ne_zero`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRCSPar

open MBL Matrix PX

variable {L : ℕ}

/-- **Definite flip parity** `b` at the site `x`: every nonzero entry `A u v` changes the label
at `x` iff `b = true`. -/
def ParAt (x : Fin L) (b : Bool) (A : Op L) : Prop :=
  ∀ u v : Config L, A u v ≠ 0 → (u x ≠ v x ↔ b = true)

/-- Every nonzero off-diagonal entry flips `x` (the diagonal part is unrestricted). -/
def OffFlip (x : Fin L) (A : Op L) : Prop :=
  ∀ u v : Config L, u ≠ v → A u v ≠ 0 → u x ≠ v x

theorem fin2_xor : ∀ p q r : Fin 2,
    (p ≠ r ↔ (xor (decide (p ≠ q)) (decide (q ≠ r))) = true) := by decide

namespace ParAt
variable {x : Fin L}

theorem of_entry {b : Bool} {A B : Op L} (hB : ParAt x b B) (h : ∀ u v, A u v ≠ 0 → B u v ≠ 0) :
    ParAt x b A := fun u v huv => hB u v (h u v huv)

theorem zero (b : Bool) : ParAt x b (0 : Op L) := fun _ _ h => absurd rfl h

theorem add {b : Bool} {A B : Op L} (hA : ParAt x b A) (hB : ParAt x b B) : ParAt x b (A + B) := by
  intro u v h
  by_cases ha : A u v = 0
  · rw [Matrix.add_apply, ha, zero_add] at h; exact hB u v h
  · exact hA u v ha

theorem neg {b : Bool} {A : Op L} (hA : ParAt x b A) : ParAt x b (-A) :=
  hA.of_entry fun u v h => by simpa using h

theorem sub {b : Bool} {A B : Op L} (hA : ParAt x b A) (hB : ParAt x b B) : ParAt x b (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem smul {b : Bool} (c : ℂ) {A : Op L} (hA : ParAt x b A) : ParAt x b (c • A) :=
  hA.of_entry fun u v h => by
    rw [Matrix.smul_apply, smul_eq_mul] at h; exact right_ne_zero_of_mul h

theorem sum {ι : Type*} {b : Bool} (s : Finset ι) (A : ι → Op L) (h : ∀ i ∈ s, ParAt x b (A i)) :
    ParAt x b (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem conjTranspose {b : Bool} {A : Op L} (hA : ParAt x b A) : ParAt x b Aᴴ := by
  intro u v h
  rw [Matrix.conjTranspose_apply] at h
  have h' : A v u ≠ 0 := fun h0 => h (by rw [h0, star_zero])
  rw [← hA v u h']
  exact ⟨fun h1 h2 => h1 h2.symm, fun h1 h2 => h1 h2.symm⟩

theorem star {b : Bool} {A : Op L} (hA : ParAt x b A) : ParAt x b (star A) := by
  rw [Matrix.star_eq_conjTranspose]; exact hA.conjTranspose

theorem mul {a b : Bool} {A B : Op L} (hA : ParAt x a A) (hB : ParAt x b B) :
    ParAt x (xor a b) (A * B) := by
  intro u v h
  rw [Matrix.mul_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha := hA u w (left_ne_zero_of_mul hw)
  have hb := hB w v (right_ne_zero_of_mul hw)
  rw [fin2_xor (u x) (w x) (v x)]
  cases a <;> cases b <;> by_cases h1 : u x ≠ w x <;> by_cases h2 : w x ≠ v x <;> simp_all

theorem comm {a b : Bool} {A B : Op L} (hA : ParAt x a A) (hB : ParAt x b B) :
    ParAt x (xor a b) (PX.comm A B) := by
  unfold PX.comm
  refine (hA.mul hB).sub ?_
  rw [Bool.xor_comm]; exact hB.mul hA

theorem diagonal (d : Config L → ℂ) : ParAt x false (Matrix.diagonal d) := by
  intro u v h
  by_cases huv : u = v
  · subst huv; simp
  · exact absurd (Matrix.diagonal_apply_ne d huv) h

theorem one : ParAt x false (1 : Op L) := by
  rw [← Matrix.diagonal_one]; exact diagonal _

theorem pinch (A : Op L) : ParAt x false (PX.pinch A) := diagonal _

/-- **Parity kills the diagonal.** -/
theorem pinch_eq_zero {A : Op L} (hA : ParAt x true A) : PX.pinch A = 0 := by
  ext u v
  unfold PX.pinch
  by_cases huv : u = v
  · subst huv
    rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    by_contra h
    exact (hA u u h).2 rfl rfl
  · rw [Matrix.diagonal_apply_ne _ huv, Matrix.zero_apply]

theorem eq_zero {A : Op L} (h1 : ParAt x true A) (h0 : ParAt x false A) : A = 0 := by
  ext u v
  by_contra h
  have e1 := h1 u v h
  have e0 := h0 u v h
  by_cases hx : u x ≠ v x
  · exact absurd (e0.1 hx) (by simp)
  · exact hx (e1.2 rfl)

/-- An operator supported off `x` keeps `x`. -/
theorem of_supportedOn {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (hx : x ∉ S) :
    ParAt x false A := by
  intro u v huv
  have hE := ImbrieModel.CrowdedRun.entries_of_support h
  constructor
  · intro hne
    exact absurd (hE.zero u v fun hall => hne (hall x hx)) huv
  · intro h; exact absurd h (by simp)

/-- Conjugation by an operator keeping `x` preserves the parity. -/
theorem conj {b : Bool} {T A : Op L} (hT : ParAt x false T) (hA : ParAt x b A) :
    ParAt x b (T * A * Star.star T) := by
  have := (hT.mul hA).mul hT.star
  simpa using this

/-- The off-diagonal part `A − pinch A` has the parity of `A`. -/
theorem offPart {b : Bool} {A : Op L} (hA : ParAt x b A) : ParAt x b (A - PX.pinch A) := by
  cases b
  · exact hA.sub (pinch A)
  · rw [pinch_eq_zero hA, sub_zero]; exact hA

/-- The off-diagonal part of an operator whose off-diagonal entries all flip `x` flips `x`. -/
theorem offPart_of_offFlip {A : Op L} (hA : OffFlip x A) : ParAt x true (A - PX.pinch A) := by
  intro u v h
  by_cases huv : u = v
  · subst huv
    exact absurd (by simp [PX.pinch]) h
  · have : (A - PX.pinch A) u v = A u v := by
      simp [PX.pinch, Matrix.diagonal_apply_ne _ huv]
    rw [this] at h
    simpa using hA u v huv h

end ParAt

/-! ### Nests -/

theorem foldl_comm_par {α : Type*} {x : Fin L} (F : α → Op L) (p : α → Bool) (l : List α)
    (hl : ∀ t ∈ l, ParAt x (p t) (F t)) :
    ∀ (Y : Op L) (b : Bool), ParAt x b Y →
      ParAt x (l.foldl (fun c t => xor (p t) c) b) (l.foldl (fun Y t => PX.comm (F t) Y) Y) := by
  induction l with
  | nil => intro Y b h; simpa using h
  | cons a l ih =>
    intro Y b h
    simp only [List.foldl_cons]
    exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ _
      ((hl a (List.mem_cons_self ..)).comm h)

theorem foldl_xor_of_not_mem {α : Type*} [DecidableEq α] (i0 : α) (l : List α) (hl : i0 ∉ l) (b : Bool) :
    l.foldl (fun c i => xor (decide (i = i0)) c) b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have ha : a ≠ i0 := fun h => hl (h ▸ List.mem_cons_self ..)
    rw [decide_eq_false ha, Bool.false_xor]
    exact ih (fun h => hl (List.mem_cons_of_mem _ h)) b

theorem foldl_xor_single {α : Type*} [DecidableEq α] (i0 : α) (l : List α) (hn : l.Nodup) (hl : i0 ∈ l)
    (b : Bool) : l.foldl (fun c i => xor (decide (i = i0)) c) b = !b := by
  induction l generalizing b with
  | nil => simp at hl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hn
    by_cases ha : a = i0
    · subst ha
      rw [decide_eq_true rfl, Bool.true_xor]
      exact foldl_xor_of_not_mem a l hn.1 _
    · rw [decide_eq_false ha, Bool.false_xor]
      exact ih hn.2 ((List.mem_cons.1 hl).resolve_left (Ne.symm ha)) b

/-! ### The weak pass: shells, seeds, words -/

namespace PXPar
variable (P : Params) (X : State L) {x : Fin L}

/-- Every PV shell is an entrywise kernel times `W`. -/
theorem pv_eq_ofScalar {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι) (f : ℝ → ℝ)
    (W : PV.Mat n σ) (t : ShellIx ι) : ∃ k, t.pv F f W = PV.ofScalar k W := by
  cases t <;> exact ⟨_, rfl⟩

/-- `pull` of a kernel times `lift W` is a kernel times `W`. -/
theorem pull_ofScalar_lift (Pt : Partition L) (k : Transfer.Cfg Pt → Transfer.Cfg Pt → ℝ)
    (W : Op L) (u v : Config L) :
    Transfer.pull Pt (PV.ofScalar k (Transfer.lift Pt W)) u v =
      (k (Transfer.enc Pt u) (Transfer.enc Pt v) : ℂ) * W u v := by
  simp only [Transfer.pull, PV.ofScalar_apply, Transfer.lift, Transfer.pad_enc Pt u v,
    ↓reduceIte, Transfer.dec_enc]

/-- **Definition check, shells.** A capped PV shell of `g` has the flip parity of `g^off`. -/
theorem Ahat_par {b : Bool} (i : X.ord.idx) (t : ShellIx X.aIdx) (h : ParAt x b (Weak.goff X i)) :
    ParAt x b (Weak.Ahat P X i t) := by
  unfold Weak.Ahat Weak.A antisym
  refine ParAt.smul _ (ParAt.smul _ (ParAt.sub ?_ (ParAt.conjTranspose ?_))) <;>
  · obtain ⟨k, hk⟩ := pv_eq_ofScalar (Weak.frame X i) (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i)) t
    rw [hk]
    refine h.of_entry fun u v huv => ?_
    rw [pull_ofScalar_lift] at huv
    exact right_ne_zero_of_mul huv

theorem goff_par {b : Bool} (i : X.ord.idx) (h : ParAt x b (X.ord.entry i).op) :
    ParAt x b (Weak.goff X i) := h.offPart

theorem D_par (h : ∀ j, ParAt x false (X.atom j).op) : ParAt x false X.D :=
  ParAt.sum _ _ fun j _ => h j

/-- The nest as a fold over `finRange`. -/
theorem nest_eq_foldl {m : ℕ} (F₀ : Op L) (w : Fin m → Weak.AccIx P X) :
    Weak.nest P X F₀ w = (List.finRange m).foldl
      (fun Y i => PX.comm (Weak.Ahat P X (w i).1.1 (w i).1.2) Y) F₀ := by
  unfold Weak.nest
  rw [List.ofFn_eq_map, List.foldl_map]

/-- **Parity of a nest**: the seed parity plus the shells' parities, mod 2. -/
theorem nest_par {m : ℕ} (F₀ : Op L) (w : Fin m → Weak.AccIx P X) (b₀ : Bool) (pw : Fin m → Bool)
    (h₀ : ParAt x b₀ F₀) (hw : ∀ i, ParAt x (pw i) (Weak.goff X (w i).1.1)) :
    ParAt x ((List.finRange m).foldl (fun c i => xor (pw i) c) b₀) (Weak.nest P X F₀ w) := by
  rw [nest_eq_foldl]
  exact foldl_comm_par (fun i => Weak.Ahat P X (w i).1.1 (w i).1.2) pw _
    (fun i _ => Ahat_par P X _ _ (hw i)) F₀ b₀ h₀

/-- Parity of a word operator. -/
theorem wOp_par (w : Weak.Word P X) (b₀ : Bool) (pw : Fin w.1 → Bool)
    (h₀ : ParAt x b₀ (Weak.sOp P X w.2.1.1))
    (hw : ∀ i, ParAt x (pw i) (Weak.goff X (w.2.1.2 i).1.1)) :
    ParAt x ((List.finRange w.1).foldl (fun c i => xor (pw i) c) b₀) (Weak.wOp P X w) :=
  (nest_par P X _ _ b₀ pw h₀ hw).smul _

/-- **Flip-parity lemma, parity form.** If the seed and the shells' principals have definite flip
parities at `x` with odd total, the diagonal part of the word vanishes. -/
theorem pinch_wOp_eq_zero_of_par (w : Weak.Word P X) (b₀ : Bool) (pw : Fin w.1 → Bool)
    (h₀ : ParAt x b₀ (Weak.sOp P X w.2.1.1))
    (hw : ∀ i, ParAt x (pw i) (Weak.goff X (w.2.1.2 i).1.1))
    (hodd : (List.finRange w.1).foldl (fun c i => xor (pw i) c) b₀ = true) :
    pinch (Weak.wOp P X w) = 0 :=
  ParAt.pinch_eq_zero (hodd ▸ wOp_par P X w b₀ pw h₀ hw)

/-- One flipping shell `i₀`, everything else keeping `x`: the word has parity `true` at `x`. -/
theorem wOp_par_single (w : Weak.Word P X) (i₀ : Fin w.1)
    (hseed : ParAt x false (Weak.sOp P X w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) :
    ParAt x true (Weak.wOp P X w) := by
  have h := wOp_par P X w false (fun i => decide (i = i₀)) hseed (fun i => by
    by_cases hi : i = i₀
    · subst hi; simpa using hflip
    · simpa [hi] using hkeep i hi)
  rwa [foldl_xor_single i₀ _ (List.nodup_finRange _) (List.mem_finRange _)] at h

/-- **The flip-parity lemma (frozen statement).** A word of the weak pass whose shell `i₀` comes
from a principal flipping `x` (`g^off` has parity `true` at `x`), while the seed and the
principals of all other shells keep `x`, has vanishing diagonal part: `gd(w) = pinch (wOp w) = 0`. -/
theorem pinch_wOp_eq_zero (w : Weak.Word P X) (i₀ : Fin w.1)
    (hseed : ParAt x false (Weak.sOp P X w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) :
    pinch (Weak.wOp P X w) = 0 :=
  ParAt.pinch_eq_zero (wOp_par_single P X w i₀ hseed hflip hkeep)

end PXPar

/-! ### Carrying through a strong step -/

section Carry
variable {x : Fin L}

theorem list_prod_par (l : List (unitaryGroup (Config L) ℂ))
    (h : ∀ g ∈ l, ParAt x false (g : Op L)) : ParAt x false ((l.prod : unitaryGroup _ ℂ) : Op L) := by
  induction l with
  | nil => simpa using ParAt.one
  | cons a l ih =>
    rw [List.prod_cons]
    have := (h a (List.mem_cons_self ..)).mul (ih fun g hg => h g (List.mem_cons_of_mem _ hg))
    simpa using this

/-- **Definition check, carrying.** `T = ∏ T_{c′}` keeps `x` when every `T_{c′}` is supported on
its cell and the gate of the cell of `x` is `1`. -/
theorem tall_par {I : Inter L} (s : StrongData I)
    (hsupp : ∀ c', MFI.SupportedOn (s.part.cell c') (s.T c').val)
    (hone : ∀ c', x ∈ s.part.cell c' → s.T c' = 1) : ParAt x false (s.Tall : Op L) := by
  unfold StrongData.Tall ImbrieModel.BHComponents.gates
  apply list_prod_par
  intro g hg
  obtain ⟨⟨S, g'⟩, hmem, rfl⟩ := List.mem_map.1 hg
  obtain ⟨c', hc'⟩ := List.mem_ofFn.1 hmem
  simp only [Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  by_cases hx : x ∈ s.part.cell c'
  · rw [hone c' hx]; exact ParAt.one
  · exact ParAt.of_supportedOn (hsupp c') hx

/-- (S2) gives `tall_par` at a site whose cell is unchanged and gets no new table (birthless). -/
theorem tall_par_of_strong {I : Inter L} (s : StrongData I) (hs : IsStrong s)
    (hx : ∀ c', x ∈ s.part.cell c' →
      (∃ c, I.st.part.cell c = s.part.cell c') ∧ ∀ τ, s.tCell τ ≠ c') :
    ParAt x false (s.Tall : Op L) :=
  tall_par s hs.T_supp fun c' h => hs.T_one c' (hx c' h).1 (hx c' h).2

/-- Carrying preserves the parity of a record. -/
theorem carry_par {b : Bool} {Pt Q : Partition L} {T : Op L} (g : Record L Pt.n)
    (hT : ParAt x false T) (hg : ParAt x b g.op) : ParAt x b (g.carry Pt Q T).op :=
  hT.conj hg

/-- After a strong step that is birthless at `x`, a record of parity `true` at `x` has `gd = 0`:
the atom it would be promoted to is `0`. -/
theorem gd_carry_eq_zero {I : Inter L} (s : StrongData I) (hs : IsStrong s) (i : I.st.ord.idx)
    (hpar : ParAt x true (I.st.ord.entry i).op)
    (hx : ∀ c', x ∈ s.part.cell c' →
      (∃ c, I.st.part.cell c = s.part.cell c') ∧ ∀ τ, s.tCell τ ≠ c') :
    Weak.gd s.out i = 0 :=
  ParAt.pinch_eq_zero (carry_par (Q := s.part) _ (tall_par_of_strong s hs hx) hpar)

/-- **The consumer form**: the word of the frozen statement, carried through a strong step that is
birthless at `x`, is promoted (at the next weak pass) to the zero atom. -/
theorem gd_carried_word_eq_zero (P : Params) (X : State L) (w : Weak.Word P X) (i₀ : Fin w.1)
    (hseed : ParAt x false (Weak.sOp P X w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1))
    (s : StrongData (Weak.out P X)) (hs : IsStrong s)
    (hx : ∀ c', x ∈ s.part.cell c' →
      (∃ c, (Weak.out P X).st.part.cell c = s.part.cell c') ∧ ∀ τ, s.tCell τ ≠ c') :
    (Weak.promote s.out (Sum.inr w)).op = 0 :=
  gd_carry_eq_zero s hs (Sum.inr w) (PXPar.wOp_par_single P X w i₀ hseed hflip hkeep) hx

end Carry

/-! ### Leaves: start terms have definite flip parity at every site -/

section Leaves
variable {x : Fin L}

theorem fin2_add_ne : ∀ p q : Fin 2, (p ≠ p + q ↔ q ≠ 0) := by decide

/-- A single-flip-mask operator `op a f` has parity `a x ≠ 0` at `x`. -/
theorem op_par (a : Config L) (f : Config L → ℝ) :
    ParAt x (decide (a x ≠ 0)) (ImbrieModel.GraphRotation.op a f) := by
  intro u v h
  unfold ImbrieModel.GraphRotation.op at h
  split_ifs at h with hv
  · subst hv
    rw [Pi.add_apply, fin2_add_ne]; simp
  · exact absurd rfl h

/-- Every prefix term (regular or generator) has definite parity at every site. -/
theorem term_par {b : Bool} (y : ImbrieModel.Prefix.Term L b) :
    ParAt x (decide (y.flip x ≠ 0)) y.value := op_par _ _

end Leaves

/-! ### Satisfiability witness

One site (`L = 1`, `x = 0`), the singleton partition (the cell of `x` is a birthless singleton),
one positive atom `Z`, two ordinary records: the principal `σˣ` (grade `1`, selected at clock `0`
with `a = k + 1`) and `Z` (grade `5`, unselected, the seed). The word `[Â_base, Z]` (seed `Z`,
one base shell of `σˣ`) satisfies the hypotheses of `pinch_wOp_eq_zero` and is **nonzero**; its
pinch is `0`. The window is set to `0` (`rq = 0`), so `f = x⁻¹`; nothing else is special. -/

namespace Wit

/-- Parameters: schedule `a_k = k + 1`, no crowding, window `0`. -/
def Pw : Params where
  s := 3
  a := fun k => k + 1
  Cph := 3
  χ := ImbrieModel.Birth.Stage.Cutoff.witness
  Ksh := 1
  Cres := 2
  Cref := 0
  Cinvt := 0
  κ := 1
  B := 2
  ε := 1 / 2
  rq := fun _ _ _ _ => 0

def x0 : Fin 1 := 0
def u0 : Config 1 := fun _ => 0
def u1 : Config 1 := fun _ => 1

def zOp : Op 1 := Matrix.diagonal fun u => if u x0 = 0 then 1 else -1
def xOp : Op 1 := fun u v => if u x0 ≠ v x0 then 1 else 0

def Xw : State 1 where
  k := 0
  part := Partition.single 1
  isPart := fun _ => false
  gate := fun _ => 1
  U := 1
  plus := 0
  aIdx := Unit
  aFin := inferInstance
  atom := fun _ => ⟨zOp, .pos 1 x0 1 univ, univ⟩
  ord := ⟨Bool, fun b => bif b then ⟨xOp, 1, x0, 1, univ⟩ else ⟨zOp, 5, x0, 1, univ⟩⟩
  pend := ⟨Empty, fun e => e.elim⟩
  Npos := fun _ _ => 0
  Nres := fun _ _ => 0

instance : Fintype Xw.ord.idx := inferInstanceAs (Fintype Bool)

/-- The principal `σˣ` and the seed record `Z`, as indices of the ledger. -/
def tI : Xw.ord.idx := true
def fI : Xw.ord.idx := false

theorem mem_sel (i : Xw.ord.idx) :
    i ∈ Weak.sel Pw Xw ↔ 1 ≤ (Xw.ord.entry i).grade ∧ (Xw.ord.entry i).grade < 2 := by
  unfold Weak.sel
  split_ifs with h
  · rw [Set.Finite.mem_toFinset]; rfl
  · exact absurd (Set.toFinite _) h

theorem true_sel : tI ∈ Weak.sel Pw Xw := (mem_sel _).2 ⟨le_rfl, by decide⟩

theorem false_not_sel : fI ∉ Weak.sel Pw Xw := by
  rw [mem_sel]; show ¬ (1 ≤ 5 ∧ 5 < 2); decide

theorem card_phys_le (B : Finset (Fin Xw.part.n)) : (Xw.part.phys B).card ≤ 1 := by
  simpa using Finset.card_le_univ (Xw.part.phys B)

theorem true_short : tI ∈ Weak.short Pw Xw := by
  unfold Weak.short
  rw [Finset.mem_filter, Weak.isLong_of_top Pw Xw rfl]
  refine ⟨true_sel, ?_⟩
  have h := card_phys_le (Xw.ord.entry tI).book
  have h' : (((Xw.part.phys (Xw.ord.entry tI).book).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
  show ¬ (3 * ((1 : ℕ) : ℝ) < _)
  push_cast; linarith

theorem base_acc : (ShellIx.base : ShellIx Xw.aIdx) ∈ Weak.acc Pw Xw tI := by
  unfold Weak.acc
  rw [Finset.mem_filter]
  refine ⟨by simp [Weak.shells, ShellIx.admissible], ?_⟩
  unfold Weak.Accepted
  rw [Weak.tGrade_of_top Pw Xw rfl]
  have h := card_phys_le (Weak.tBook Xw tI ShellIx.base)
  have h' : (((Xw.part.phys (Weak.tBook Xw tI ShellIx.base)).card : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast h
  have hg : (Xw.ord.entry tI).grade + ((ShellIx.base : ShellIx Xw.aIdx).conns.map
      fun j => (Xw.atom j).grade).sum = 1 := rfl
  rw [hg]
  show _ ≤ (3 : ℝ) * ((1 : ℕ) : ℝ)
  push_cast; linarith

theorem mem_accSet : ((tI, ShellIx.base) : Xw.ord.idx × ShellIx Xw.aIdx) ∈ Weak.accSet Pw Xw := by
  unfold Weak.accSet
  rw [Finset.mem_biUnion]
  exact ⟨tI, true_short, Finset.mem_image.2 ⟨_, base_acc, rfl⟩⟩

/-- The seed: the unselected record `Z`. -/
def seed : Weak.Seed Pw Xw := ⟨(fI, .unsel), false_not_sel⟩

/-- The shell: the base shell of the principal `σˣ`. -/
def sh : Weak.AccIx Pw Xw := ⟨(tI, ShellIx.base), mem_accSet⟩

theorem retained : Weak.Retained Pw Xw seed (fun _ : Fin 1 => sh) := by
  intro i
  refine ⟨⟨0, by show 0 < 1; omega⟩, ?_⟩
  exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_univ _),
    Finset.mem_union_left _ (Finset.mem_univ _)⟩

/-- **The witness word** `[Â_base(σˣ), Z]`. -/
def w : Weak.Word Pw Xw := ⟨1, ⟨(seed, fun _ => sh), le_rfl, retained⟩⟩

/-- The flipping shell index. -/
def i0 : Fin w.1 := show Fin 1 from 0

theorem hseed : ParAt x0 false (Weak.sOp Pw Xw w.2.1.1) := ParAt.diagonal _

theorem xOp_offFlip : OffFlip x0 xOp := by
  intro u v _ h
  by_contra hx
  exact h (by simp [xOp, hx])

theorem hflip : ParAt x0 true (Weak.goff Xw (w.2.1.2 i0).1.1) :=
  ParAt.offPart_of_offFlip xOp_offFlip

theorem hkeep : ∀ i : Fin w.1, i ≠ i0 → ParAt x0 false (Weak.goff Xw (w.2.1.2 i).1.1) := by
  intro i hi; exact absurd (Subsingleton.elim (α := Fin 1) i i0) hi

/-! #### The word is nonzero -/

theorem gap_swap {n : ℕ} {σ ι : Type*} [Fintype ι] (F : PV.Frame n σ ι) (l r : ℕ)
    (c c' : PV.Cfg n σ) : F.gap l r c' c = - F.gap l r c c' := by
  simp only [PV.Frame.gap, PV.Frame.Δ, ← Finset.sum_neg_distrib, neg_sub]

theorem lo_eq (B : Finset (Fin Xw.part.n)) : lo B = 0 := by
  unfold lo; split_ifs with h
  · have : (B.min' h).val < 1 := (B.min' h).isLt
    omega
  · rfl

theorem ev_eq (c : Transfer.Cfg Xw.part) :
    (Weak.frame Xw tI).ev ((Weak.frame Xw tI).win 0 0) c = c := by
  funext j
  rw [PV.Frame.ev_apply]
  split_ifs with h
  · rfl
  · exfalso; apply h
    rw [PV.Frame.mem_win]
    have hj : j.val < 1 := j.isLt
    change lo (Xw.ord.entry tI).book ≤ j.val + 0 ∧ j.val ≤ hi (Xw.ord.entry tI).book + 0
    rw [lo_eq]; omega

theorem val_enc (u : Config 1) (j : Xw.aIdx) :
    ((Weak.frame Xw tI).atom j).val (Transfer.enc Xw.part u) = (zOp u u).re := by
  show (zOp _ _).re = _
  have hs : PV.splice (Xw.atom j).book (Transfer.enc Xw.part u)
      (fun _ => 0) = Transfer.enc Xw.part u := by
    funext j'
    unfold PV.splice
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_univ j') h
  rw [hs, Transfer.dec_enc]

theorem gap_val : (Weak.frame Xw tI).gap 0 0 (Transfer.enc Xw.part u0)
    (Transfer.enc Xw.part u1) = 2 := by
  simp only [PV.Frame.gap, PV.Frame.Δ, ev_eq, val_enc]
  have hc : Fintype.card Xw.aIdx = 1 := rfl
  simp [zOp, u0, u1, x0, hc]
  norm_num

theorem fd_eq : Weak.fd Pw Xw tI = fun x => x⁻¹ := by
  unfold Weak.fd
  have : Weak.win Pw Xw tI = 0 := by simp [Weak.win, Pw]
  rw [this]; funext y; simp [PX.fW]

theorem goff_u (u v : Config 1) (h : u ≠ v) : Weak.goff Xw tI u v = 1 := by
  have hx : u x0 ≠ v x0 := by
    intro e; apply h; funext i; rwa [Subsingleton.elim i x0]
  show (xOp - pinch xOp) u v = 1
  simp [xOp, pinch, hx]

theorem A_entry : Weak.A Pw Xw tI ShellIx.base u0 u1 = 1 / 2 := by
  have h01 : u0 ≠ u1 := fun e => by simpa [u0, u1] using congrFun e x0
  unfold Weak.A antisym
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
  obtain ⟨k, hk⟩ := PXPar.pv_eq_ofScalar (Weak.frame Xw tI) (Weak.fd Pw Xw tI)
    (Transfer.lift Xw.part (Weak.goff Xw tI)) ShellIx.base
  have hk' : ShellIx.pv (Weak.frame Xw tI) (Weak.fd Pw Xw tI)
      (Transfer.lift Xw.part (Weak.goff Xw tI)) ShellIx.base =
      PV.ofScalar (fun c c' => Weak.fd Pw Xw tI ((Weak.frame Xw tI).gap 0 0 c c'))
        (Transfer.lift Xw.part (Weak.goff Xw tI)) := rfl
  rw [hk', PXPar.pull_ofScalar_lift, PXPar.pull_ofScalar_lift, goff_u _ _ h01,
    goff_u _ _ (Ne.symm h01),
    gap_swap (Weak.frame Xw tI) 0 0 (Transfer.enc Xw.part u0) (Transfer.enc Xw.part u1), gap_val,
    fd_eq]
  simp only [mul_one, Complex.star_def, Complex.conj_ofReal]
  push_cast
  norm_num

theorem tM_pos : 0 < Weak.tM Pw Xw tI ShellIx.base := by
  unfold Weak.tM Params.M Weak.tWeight Params.Γ
  simp only [ShellIx.conns, List.map_nil, List.prod_nil, mul_one]
  have hε : (0 : ℝ) < Pw.ε := by show (0 : ℝ) < 1 / 2; norm_num
  have : 0 < Pw.ε ^ (Pw.B - 1) := Real.rpow_pos_of_pos hε _
  have hK : Pw.Ksh = 1 := rfl
  have hd : Pw.δaux = 1 := rfl
  have hw : (Xw.ord.entry tI).weight = 1 := rfl
  rw [hK, hd, hw, one_pow]
  positivity

theorem cap_ne : Weak.cap Pw Xw tI ShellIx.base ≠ 0 := by
  unfold Weak.cap
  split_ifs with hc h
  · exact one_ne_zero
  · exact one_ne_zero
  · have hA : 0 < ‖Weak.A Pw Xw tI ShellIx.base‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    exact (lt_min one_pos (div_pos tM_pos hA)).ne'

theorem wOp_entry : Weak.wOp Pw Xw w u0 u1 = - (Weak.cap Pw Xw tI ShellIx.base : ℂ) := by
  have hc : Weak.coef Pw Xw seed 1 = 1 := by simp [Weak.coef, seed]
  show (((Weak.coef Pw Xw seed 1 : ℝ) : ℂ) • Weak.nest Pw Xw zOp (fun _ : Fin 1 => sh)) u0 u1 = _
  rw [hc, Weak.nest]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, PX.comm, zOp,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply]
  have hA := A_entry
  simp only [sh, Weak.Ahat, Matrix.smul_apply, hA]
  simp [u0, u1]
  ring

/-- **The word is nonzero.** -/
theorem wOp_ne_zero : Weak.wOp Pw Xw w ≠ 0 := by
  intro h
  have := wOp_entry
  rw [h, Matrix.zero_apply] at this
  exact cap_ne (by exact_mod_cast neg_eq_zero.1 this.symm)

/-- **Satisfiability witness** for `pinch_wOp_eq_zero`: parameters, a state, a word, a shell index
and a site satisfying all its hypotheses, with a nonzero word operator (so the conclusion
`pinch = 0` is not the triviality `wOp = 0`). -/
theorem witness : ∃ (P : Params) (X : State 1) (w : Weak.Word P X) (i₀ : Fin w.1) (x : Fin 1),
    ParAt x false (Weak.sOp P X w.2.1.1) ∧
    ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1) ∧
    (∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) ∧
    Weak.wOp P X w ≠ 0 ∧ pinch (Weak.wOp P X w) = 0 :=
  ⟨Pw, Xw, w, i0, x0, hseed, hflip, hkeep, wOp_ne_zero,
    PXPar.pinch_wOp_eq_zero Pw Xw w i0 hseed hflip hkeep⟩

/-! #### The carried form: the trivial strong step is strong here and birthless at `x0` -/

theorem strong_wit : IsStrong (trivialStep (Weak.out Pw Xw)) where
  coarsen := Partition.Refines.refl _
  T_supp := fun _ _ _ _ => Commute.one_right _
  T_one := fun _ _ _ => rfl
  herm := fun τ => τ.elim
  diag := fun τ => τ.elim
  supp := fun τ => τ.elim
  core := fun τ => τ.elim
  comm := fun j _ => by
    show Commute ((ImbrieModel.BHComponents.gates
      ((Weak.out Pw Xw).st.part.parts fun _ => 1) : unitaryGroup _ ℂ) : Op 1) _
    rw [gates_one]; exact Commute.one_left _
  seedBase := fun _ _ _ => by
    refine ⟨⟨0, by show 0 < 1; omega⟩, fun i _ => ?_⟩
    have := Xw.part.mem_cellOf i
    have h1 : (Xw.part.cellOf i).val < 1 := (Xw.part.cellOf i).isLt
    have e : Xw.part.cellOf i = ⟨0, by show 0 < 1; omega⟩ := Fin.ext (by simp only; omega)
    rw [e] at this
    exact this
  locA := fun _ _ h => by simp [trivialStep] at h
  locQ := fun _ _ h => by simp [trivialStep] at h

/-- **Satisfiability witness, carried form**: the hypotheses of `gd_carried_word_eq_zero` hold
for the witness word and the trivial strong step; the promoted atom is `0`. -/
theorem witness_carry :
    (Weak.promote (trivialStep (Weak.out Pw Xw)).out (Sum.inr w)).op = 0 :=
  gd_carried_word_eq_zero Pw Xw w i0 hseed hflip hkeep _ strong_wit
    fun c' _ => ⟨⟨c', rfl⟩, fun τ => τ.elim⟩

end Wit

end QRCSPar
