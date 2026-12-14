import imbrie.QRGLScl
import imbrie.QPMRStart
import imbrie.QRM11L
import imbrie.I1YDefs
import imbrie.I1YRoster
import imbrie.I1YSkel
import imbrie.I1ZDefs
import imbrie.I1ZRoster
import imbrie.I1ZSkel

/-! # QRGLSclStart · proof of `QRGLScl.SclStartStmt` (the canonical start at `ω` and `t ω`)

Mirrors `QPMRStart` (measurability of the start's operators) with "scaled by `t`" in place of
"Borel": a two-point family of samples `ω true = smulD t (ω false)`; regular sectors have rows scaled by
`t`, generators (`invert`: `f_{tδ}(t x) = t⁻¹ f_δ x`) rows equal, so brackets with generators are
again scaled by `t`, and the frame `U = exp (total generators) …` is equal.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QRM11L

namespace QRGLScl.StartAux

open PX.FC PX.SB I1ZRoster I1ZSkel I1YRoster I1YSkel I1YDefs I1ZDefs QPMRStart

/-- Two samples: `ω true` is `ω false` dilated by `t > 0`. -/
structure HS (t : ℝ) (ω : Bool → Disorder) : Prop where
  pos : 0 < t
  eq : ω true = smulD t (ω false)

section Scalars
variable {t : ℝ} {ω : Bool → Disorder}

theorem bareEnergy_scl (h : HS t ω) (o : ℤ) {L : ℕ} (s : Config L) :
    bareEnergy (ω true) o s = t * bareEnergy (ω false) o s := by
  unfold bareEnergy
  rw [h.eq, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [field, smulD]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bond, smulD]; ring

theorem radius_scl (h : HS t ω) (Q : Birth.Geometry.Ival) :
    Birth.Records.radius Q (ω true) = t * Birth.Records.radius Q (ω false) := by
  unfold Birth.Records.radius
  rw [h.eq]
  have : (∑ x ∈ Q.sites, (field (smulD t (ω false)) x ^ 2 + transverse (smulD t (ω false)) x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (smulD t (ω false)) k ^ 2) =
      t ^ 2 * (∑ x ∈ Q.sites, (field (ω false) x ^ 2 + transverse (ω false) x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (ω false) k ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [field, transverse, smulD]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [bond, smulD]; ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq h.pos.le]

theorem fδ_scl (χ : Birth.Stage.Cutoff) {u : ℝ} (hu : u ≠ 0) (δ x : ℝ) :
    χ.fδ (u * δ) (u * x) = u⁻¹ * χ.fδ δ x := by
  unfold Birth.Stage.Cutoff.fδ
  rw [mul_div_mul_left _ _ hu]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem cutoff_scl (h : HS t ω) (n : Birth.Stage.Numerics) (o : ℤ) (I : Birth.Geometry.Ival) :
    Prefix.cutoff n (ω true) o I = t * Prefix.cutoff n (ω false) o I := by
  unfold Prefix.cutoff
  rw [radius_scl h, mul_assoc]

end Scalars

/-! ## Families of sectors with scaled rows -/

section Sectors
variable {L : ℕ}

/-- **A pair of sectors (at `true`, `false`) with the data of a roster term, rows scaled by `c`.** -/
def RegS (c : ℝ) {b : Bool} (f : Bool → Prefix.Term L b) (y : RT L) : Prop :=
  (∀ x, skOf (f x) = y.sk) ∧ ∀ s, (f true).row s = c * (f false).row s

inductive LS (c : ℝ) {b : Bool} : (Bool → List (Prefix.Term L b)) → List (RT L) → Prop
  | nil {xs : Bool → List (Prefix.Term L b)} : (∀ x, xs x = []) → LS c xs []
  | cons {xs : Bool → List (Prefix.Term L b)} {y : RT L} {ys : List (RT L)}
      (h : Bool → Prefix.Term L b) (t : Bool → List (Prefix.Term L b)) :
      (∀ x, xs x = h x :: t x) → RegS c h y → LS c t ys → LS c xs (y :: ys)

variable {c c' : ℝ}

theorem LS.congr {b : Bool} {xs xs' : Bool → List (Prefix.Term L b)} {ys : List (RT L)}
    (h : LS c xs ys) (e : ∀ x, xs x = xs' x) : LS c xs' ys := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem LS.lsk {b : Bool} {xs : Bool → List (Prefix.Term L b)} {ys : List (RT L)} (h : LS c xs ys) :
    ∀ x, LSk (xs x) ys := by
  induction h with
  | nil e => intro x; rw [e x]; rfl
  | cons h t e hh _ ih => intro x; rw [e x]; exact lsk_cons.mpr ⟨hh.1 x, ih x⟩

theorem ls_append {b : Bool} {xs xs' : Bool → List (Prefix.Term L b)} {ys ys' : List (RT L)}
    (h : LS c xs ys) (h' : LS c xs' ys') : LS c (fun x => xs x ++ xs' x) (ys ++ ys') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons hd t e hh _ ih => exact LS.cons hd _ (fun x => by simp [e x]) hh ih

theorem ls_single {b : Bool} {f : Bool → Prefix.Term L b} {y : RT L} (h : RegS c f y) :
    LS c (fun x => [f x]) [y] := LS.cons f (fun _ => []) (fun _ => rfl) h (LS.nil fun _ => rfl)

theorem ls_filter {b : Bool} {xs : Bool → List (Prefix.Term L b)} {ys : List (RT L)}
    {p : Prefix.Term L b → Bool} {q : RT L → Bool} (h : LS c xs ys)
    (hpq : ∀ a y, skOf a = y.sk → p a = q y) :
    LS c (fun x => (xs x).filter p) (ys.filter q) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | @cons xs y ys hd t e hh _ ih =>
    by_cases hq : q y = true
    · rw [List.filter_cons_of_pos hq]
      refine LS.cons hd (fun x => (t x).filter p) (fun x => ?_) hh ih
      rw [e x, List.filter_cons_of_pos (by rw [hpq _ _ (hh.1 x)]; exact hq)]
    · rw [List.filter_cons_of_neg hq]
      refine ih.congr fun x => ?_
      rw [e x, List.filter_cons_of_neg (by rw [hpq _ _ (hh.1 x)]; exact hq)]

theorem ls_flatMap {b d : Bool} {xs : Bool → List (Prefix.Term L b)} {ys : List (RT L)}
    {B : Bool → Prefix.Term L b → List (Prefix.Term L d)} {g : RT L → List (RT L)} (h : LS c xs ys)
    (hB : ∀ (f : Bool → Prefix.Term L b) y, RegS c f y → LS c' (fun x => B x (f x)) (g y)) :
    LS c' (fun x => (xs x).flatMap (B x)) (ys.flatMap g) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    rw [List.flatMap_cons]
    refine (ls_append (hB hd _ hh) ih).congr fun x => ?_
    simp [e x]

theorem ls_map {b d : Bool} {xs : Bool → List (Prefix.Term L b)} {ys : List (RT L)}
    {M : Bool → Prefix.Term L b → Prefix.Term L d} {g : RT L → RT L} (h : LS c xs ys)
    (hM : ∀ (f : Bool → Prefix.Term L b) y, RegS c f y → RegS c' (fun x => M x (f x)) (g y)) :
    LS c' (fun x => (xs x).map (M x)) (ys.map g) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    exact LS.cons (fun x => M x (hd x)) (fun x => (t x).map (M x)) (fun x => by simp [e x])
      (hM hd _ hh) ih

theorem ls_range {b : Bool} (N : ℕ) {f : ℕ → Bool → List (Prefix.Term L b)} {g : ℕ → List (RT L)}
    (h : ∀ k, LS c (f k) (g k)) :
    LS c (fun x => (List.range N).flatMap fun k => f k x) ((List.range N).flatMap g) := by
  induction N with
  | zero => exact LS.nil fun _ => rfl
  | succ N ih =>
    rw [List.range_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ls_append ih (h N)

theorem LS.get {b : Bool} {xs : Bool → List (Prefix.Term L b)} {ys : List (RT L)} (h : LS c xs ys) :
    ∀ (p : ℕ) (hp : p < ys.length), RegS c (fun x => (xs x).getD p (dT b)) ys[p] := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 y0 ys0 hd t e hh _ ih =>
    intro p hp
    cases p with
    | zero =>
      refine ⟨fun x => ?_, fun s => ?_⟩
      · simpa [e x] using hh.1 x
      · simpa [e] using hh.2 s
    | succ p =>
      have := ih p (by simpa using hp)
      refine ⟨fun x => ?_, fun s => ?_⟩
      · simpa [e x] using this.1 x
      · simpa [e] using this.2 s

theorem value_scl {b : Bool} {f : Bool → Prefix.Term L b} {y : RT L} (hf : RegS c f y) :
    (f true).value = (c : ℂ) • (f false).value := by
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  ext s u
  simp only [Prefix.Term.value, GraphRotation.op, e, Matrix.smul_apply]
  by_cases h : u = s + y.flip
  · simp [h, hf.2 s]
  · simp [h]

theorem total_scl {b : Bool} {gs : Bool → List (Prefix.Term L b)} {gs' : List (RT L)}
    (h : LS c gs gs') : Prefix.total (gs true) = (c : ℂ) • Prefix.total (gs false) := by
  induction h with
  | nil e => simp [e]
  | cons hd t e hh _ ih =>
    simp only [e, Prefix.total_cons, ih, value_scl hh, smul_add]

end Sectors

/-! ## The constructors of the prefix -/

section Prims
variable {L : ℕ} {t : ℝ} {ω : Bool → Disorder}

theorem regS_leaf (h : HS t ω) (γ : ℝ) (o : ℤ) (i : Fin L) :
    RegS t (fun x => Prefix.leaf γ (ω x) o i) (rLeaf i) := by
  refine ⟨fun _ => rfl, fun s => ?_⟩
  show γ * transverse (ω true) (o + i.val) = t * (γ * transverse (ω false) (o + i.val))
  rw [h.eq]
  simp only [transverse, smulD]; ring

theorem regS_scale {c : ℝ} {f : Bool → Prefix.Regular L} {y y' : RT L} (hf : RegS c f y) (a : ℝ)
    (hy : y'.sk = y.sk) : RegS c (fun x => Prefix.scale a (f x)) y' :=
  ⟨fun x => by rw [hy]; exact hf.1 x, fun s => by
    show a * (f true).row s = c * (a * (f false).row s)
    rw [hf.2 s]; ring⟩

theorem regS_off {c : ℝ} {f : Bool → Prefix.Regular L} {y : RT L} (hf : RegS c f y) :
    RegS c (fun x => Prefix.offPart (f x)) (yOff y) := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  simp only [Prefix.offPart, Prefix.scale]
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  simp only [e]
  show _ * (f true).row s = c * (_ * (f false).row s)
  rw [hf.2 s]; ring

theorem regS_diag {c : ℝ} {f : Bool → Prefix.Regular L} {y : RT L} (hf : RegS c f y) :
    RegS c (fun x => Prefix.diagonalPart (f x)) (yDiag y) := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  simp only [Prefix.diagonalPart, Prefix.scale]
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  simp only [e]
  show _ * (f true).row s = c * (_ * (f false).row s)
  rw [hf.2 s]; ring

theorem gap_scl (h : HS t ω) (o : ℤ) {f : Bool → Prefix.Regular L} {y : RT L}
    (hf : ∀ x, skOf (f x) = y.sk) (s : Config L) :
    Prefix.gap (ω true) o (f true) s = t * Prefix.gap (ω false) o (f false) s := by
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf x)).2.2
  unfold Prefix.gap
  rw [e true, e false, bareEnergy_scl h, bareEnergy_scl h, mul_sub]

theorem regS_invert (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (o : ℤ)
    {f : Bool → Prefix.Regular L} {y : RT L} (hf : RegS t f y) :
    RegS 1 (fun x => Prefix.invert χ n (ω x) o (f x)) y := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  have e := fun x => sk_eq_iff.mp (hf.1 x)
  have hv : ∀ x, (f x).visit = y.visit := fun x => (e x).2.1
  show χ.fδ (Prefix.cutoff n (ω true) o (f true).visit) (Prefix.gap (ω true) o (f true) s) *
      (f true).row s = 1 * (χ.fδ (Prefix.cutoff n (ω false) o (f false).visit)
        (Prefix.gap (ω false) o (f false) s) * (f false).row s)
  rw [hv true, hv false, cutoff_scl h, gap_scl h o hf.1, fδ_scl χ h.pos.ne', hf.2 s]
  have := h.pos.ne'
  field_simp

theorem regS_residual (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) {f : Bool → Prefix.Regular L} {y : RT L} (hf : RegS t f y) :
    RegS t (fun x => Prefix.residual χ n (ω x) o (f x)) y := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  have hi := (regS_invert h χ n o hf).2 s
  show (f true).row s - Prefix.gap (ω true) o (f true) s *
      (Prefix.invert χ n (ω true) o (f true)).row s = t * ((f false).row s -
        Prefix.gap (ω false) o (f false) s * (Prefix.invert χ n (ω false) o (f false)).row s)
  rw [gap_scl h o hf.1, hf.2 s, hi]
  ring

theorem regS_bracket {c : ℝ} {g : Bool → Prefix.Generator L} {f : Bool → Prefix.Regular L}
    {g' y : RT L} (hg : RegS 1 g g') (hf : RegS c f y) :
    RegS c (fun x => Prefix.bracket (g x) (f x)) (rBracket g' y) := by
  have eg := fun x => sk_eq_iff.mp (hg.1 x)
  have ef := fun x => sk_eq_iff.mp (hf.1 x)
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [sk_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [Prefix.bracket, rBracket, (eg x).1, (ef x).1]
    · simp [Prefix.bracket, rBracket, (eg x).2.1, (ef x).2.1]
    · simp [Prefix.bracket, rBracket, (eg x).2.2, (ef x).2.2]
  · simp only [Prefix.bracket]
    simp only [fun x => (eg x).2.2, fun x => (ef x).2.2]
    rw [hg.2 s, hg.2 (s + y.flip), hf.2 s, hf.2 (s + g'.flip)]
    ring

end Prims

/-! ## Lists and the run -/

section Lists
variable {L : ℕ} {t : ℝ} {ω : Bool → Disorder}

theorem ls_children {c : ℝ} {g : Bool → Prefix.Generator L} {g' : RT L} (hg : RegS 1 g g')
    {xs : Bool → List (Prefix.Regular L)} {ys : List (RT L)} (h : LS c xs ys) :
    LS c (fun x => Prefix.children (g x) (xs x)) (rChildren g' ys) := by
  unfold Prefix.children rChildren
  refine ls_flatMap h (B := fun x a => if Prefix.Joins (g x).visit a.visit then
    [Prefix.bracket (g x) a] else []) ?_
  intro f y hf
  have hj : ∀ x, Prefix.Joins (g x).visit (f x).visit ↔ rJoins g'.visit y.visit = true := by
    intro x
    rw [(sk_eq_iff.mp (hg.1 x)).2.1, (sk_eq_iff.mp (hf.1 x)).2.1]; simp [rJoins, Prefix.Joins]
  by_cases hJ : rJoins g'.visit y.visit = true
  · simp only [hJ, ite_true]
    refine (ls_single (regS_bracket hg hf)).congr fun x => ?_
    simp [(hj x).mpr hJ]
  · simp only [hJ]
    exact LS.nil fun x => by simp [hj x, hJ]

theorem ls_layer {c : ℝ} {gs : Bool → List (Prefix.Generator L)} {gs' : List (RT L)}
    (hg : LS 1 gs gs') {xs : Bool → List (Prefix.Regular L)} {ys : List (RT L)} (h : LS c xs ys)
    (p : ℕ) : LS c (fun x => Prefix.layer (gs x) (xs x) p) (rLayer gs' ys p) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    refine ls_flatMap hg (B := fun x g => Prefix.children g (Prefix.layer (gs x) (xs x) p)) ?_
    intro f y hf
    exact ls_children hf ih

theorem ls_scale {c : ℝ} {xs : Bool → List (Prefix.Regular L)} {ys : List (RT L)} (h : LS c xs ys)
    (a : ℝ) (q : ℚ) : LS c (fun x => (xs x).map (Prefix.scale a)) (ys.map (rScale q)) :=
  ls_map h (M := fun _ => Prefix.scale a) (fun _ _ hf => regS_scale hf a rfl)

theorem ls_correction {c : ℝ} {gs : Bool → List (Prefix.Generator L)} {gs' : List (RT L)}
    (hg : LS 1 gs gs') {off ord : Bool → List (Prefix.Regular L)} {off' ord' : List (RT L)}
    (ho : LS c off off') (hr : LS c ord ord') (k : ℕ) :
    LS c (fun x => Prefix.correction (gs x) (off x) (ord x) k) (rCorrection gs' off' ord' k) :=
  ls_append (ls_scale (ls_layer hg ho _) _ _) (ls_scale (ls_layer hg hr _) _ _)

theorem ls_leaves (h : HS t ω) (γ : ℝ) (o : ℤ) (L : ℕ) :
    LS t (fun x => Prefix.leaves γ (ω x) o L) (rLeaves L) := by
  unfold Prefix.leaves rLeaves
  have key : ∀ (m : ℕ) (f : Fin m → Fin L),
      LS t (fun x => List.ofFn fun i => Prefix.leaf γ (ω x) o (f i))
        (List.ofFn fun i => rLeaf (f i)) := by
    intro m
    induction m with
    | zero => intro f; exact LS.nil fun _ => rfl
    | succ m ih =>
      intro f
      simp only [List.ofFn_succ]
      exact LS.cons (fun x => Prefix.leaf γ (ω x) o (f 0))
        (fun x => List.ofFn fun i => Prefix.leaf γ (ω x) o (f i.succ)) (fun _ => rfl)
        (regS_leaf h γ o (f 0)) (ih _)
  exact key L id

/-- **A prefix state with scaled sectors against a roster state; the frame equal.** -/
structure RunS (t : ℝ) {N : ℕ} (s : Bool → Prefix.State L N) (r : RState L) : Prop where
  diag : LS t (fun x => (s x).diagonal) r.diagonal
  reg : LS t (fun x => (s x).regular) r.regular
  U : ((s true).U : Op L) = (s false).U

theorem sel_pq' (j : ℕ) (a : Prefix.Regular L) (y : RT L) (h : skOf a = y.sk) :
    Prefix.select j a = rSelect j y := by
  simp [Prefix.select, rSelect, (sk_eq_iff.mp h).1]

theorem runS_advance (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) (N j : ℕ) {s : Bool → Prefix.State L N} {r : RState L} (hr : RunS t s r) :
    RunS t (fun x => Prefix.advance χ n (ω x) o j (s x)) (yAdvance N j r) := by
  have hc : LS t (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (rSelect j)) := ls_filter hr.reg (sel_pq' j)
  have hn : LS t (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !rSelect j a) :=
    ls_filter hr.reg (fun a y ha => by rw [sel_pq' j a y ha])
  have hds : LS t (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) :=
    ls_append hr.diag (ls_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => regS_diag hf)
  have hoff : LS t (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) :=
    ls_map hc (M := fun _ => Prefix.offPart) fun f y hf => regS_off hf
  have hgs : LS 1 (fun x => Prefix.generators χ n (ω x) o j (s x)) (yGens j r) := by
    have := ls_map hc (M := fun x a => Prefix.invert χ n (ω x) o (Prefix.offPart a))
      (g := yOff) fun f y hf => regS_invert h χ n o (regS_off hf)
    refine (this.congr fun x => ?_)
    simp [Prefix.generators, List.map_map, Function.comp_def]
  have hord := ls_append hds hn
  have hcor := fun k => ls_correction hgs hoff hord k
  refine ⟨hds, ls_append hn (ls_range N hcor), ?_⟩
  show (((Prefix.rotation (Prefix.generators χ n (ω true) o j (s true)) * (s true).U :
      Matrix.unitaryGroup (Config L) ℂ) : Op L)) =
    (((Prefix.rotation (Prefix.generators χ n (ω false) o j (s false)) * (s false).U :
      Matrix.unitaryGroup (Config L) ℂ) : Op L))
  have ht : Prefix.total (Prefix.generators χ n (ω true) o j (s true)) =
      Prefix.total (Prefix.generators χ n (ω false) o j (s false)) := by
    have := total_scl hgs
    simpa using this
  simp [Prefix.rotation, ht, hr.U]

end Lists

/-! ## The run -/

section RunSec
variable {L : ℕ} {t : ℝ} {ω : Bool → Disorder}

theorem runS_run (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ k, RunS t (fun x => Prefix.run χ n N mask γ (ω x) o L k) (yRun N mask o L k)
  | 0 => by
    refine ⟨LS.nil fun _ => rfl, ?_, rfl⟩
    exact ls_filter (ls_leaves h γ o L) (fun a y ha => by simp [(sk_eq_iff.mp ha).2.1])
  | k + 1 => runS_advance h χ n o N (k + 1) (runS_run h χ n N mask γ o k)

theorem adv_dataS (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) (N j : ℕ) {s : Bool → Prefix.State L N} {r : RState L} (hr : RunS t s r) :
    LS 1 (fun x => Prefix.generators χ n (ω x) o j (s x)) (yGens j r) ∧
    LS t (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) ∧
    LS t (fun x => ((s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart) ++ (s x).regular.filter fun a => !Prefix.select j a)
      ((r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) ++
        r.regular.filter fun a => !rSelect j a) := by
  have hc : LS t (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (rSelect j)) := ls_filter hr.reg (sel_pq' j)
  have hn : LS t (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !rSelect j a) :=
    ls_filter hr.reg (fun a y ha => by rw [sel_pq' j a y ha])
  have hds : LS t (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) :=
    ls_append hr.diag (ls_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => regS_diag hf)
  have hoff : LS t (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) :=
    ls_map hc (M := fun _ => Prefix.offPart) fun f y hf => regS_off hf
  refine ⟨?_, hoff, ls_append hds hn⟩
  have := ls_map hc (M := fun x a => Prefix.invert χ n (ω x) o (Prefix.offPart a))
    (g := yOff) fun f y hf => regS_invert h χ n o (regS_off hf)
  refine this.congr fun x => ?_
  simp [Prefix.generators, List.map_map, Function.comp_def]

theorem tailS (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ (k : ℕ) (j : (rTailFam (yRun N mask o L k).tail).idx),
      RegS t (fun x => (tailFam (Prefix.run χ n N mask γ (ω x) o L k).tail).term
        ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L k).tail).e.symm j))
        ((rTailFam (yRun N mask o L k).tail).term j)
  | 0, j => Empty.elim j
  | k + 1, j => by
    have ih := tailS h χ n N mask γ o k
    have hr := runS_run h χ n N mask γ o (L := L) k
    obtain ⟨hgs, hoff, hord⟩ := adv_dataS h χ n o N (k + 1) hr
    refine ⟨fun x => (tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).sk_symm j, ?_⟩
    intro s
    rcases j with ⟨i, m, p⟩ | ⟨kk, p⟩
    · have e1 : ∀ x, (tailFam (Prefix.run χ n N mask γ (ω x) o L (k + 1)).tail).term
          ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).e.symm
            (Sum.inl ⟨i, m, p⟩)) =
          Prefix.scale ((m.factorial : ℝ)⁻¹)
            ((Prefix.layer (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
              [(tailFam (Prefix.run χ n N mask γ (ω x) o L k).tail).term
                ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L k).tail).e.symm i)] m).getD p.val
              (dT false)) := fun x =>
        (ev_add_inl _ _ _).trans (ev_rotate _ _ i m p)
      have hl := ls_layer hgs (ls_single (ih i)) m
      have := (hl.get p.val p.2).2 s
      simp only [e1]
      show (m.factorial : ℝ)⁻¹ * _ = t * ((m.factorial : ℝ)⁻¹ * _)
      rw [this]; ring
    · have e1 : ∀ x, (tailFam (Prefix.run χ n N mask γ (ω x) o L (k + 1)).tail).term
          ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).e.symm
            (Sum.inr ⟨kk, p⟩)) =
          ((Prefix.correction (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
              (((Prefix.run χ n N mask γ (ω x) o L k).regular.filter (Prefix.select (k + 1))).map
                Prefix.offPart)
              (((Prefix.run χ n N mask γ (ω x) o L k).diagonal ++
                ((Prefix.run χ n N mask γ (ω x) o L k).regular.filter (Prefix.select (k + 1))).map
                  Prefix.diagonalPart) ++
                (Prefix.run χ n N mask γ (ω x) o L k).regular.filter
                  (fun a => !Prefix.select (k + 1) a)) (kk + N)).getD p.val (dT false)) := fun x =>
        (ev_add_inr _ _ _).trans (ev_series _ _)
      have hl := ls_correction hgs hoff hord (kk + N)
      have := (hl.get p.val p.2).2 s
      simp only [e1]
      exact this

end RunSec

/-! ## The pending families -/

section PendS
variable {L : ℕ} {t : ℝ} {ω : Bool → Disorder}

inductive ELS (c : ℝ) : (Bool → List (PE L)) → List (ROrig L) → Prop
  | nil {xs : Bool → List (PE L)} : (∀ x, xs x = []) → ELS c xs []
  | cons {xs : Bool → List (PE L)} {r : ROrig L} {rs : List (ROrig L)}
      (f : Bool → r.fam.idx → Prefix.Regular L) (t : Bool → List (PE L)) :
      (∀ x, xs x = ⟨r, f x⟩ :: t x) → (∀ j, RegS c (fun x => f x j) (r.fam.term j)) →
      ELS c t rs → ELS c xs (r :: rs)

theorem ELS.congr {c : ℝ} {xs xs' : Bool → List (PE L)} {rs : List (ROrig L)} (h : ELS c xs rs)
    (e : ∀ x, xs x = xs' x) : ELS c xs' rs := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem els_append {c : ℝ} {xs xs' : Bool → List (PE L)} {rs rs' : List (ROrig L)}
    (h : ELS c xs rs) (h' : ELS c xs' rs') : ELS c (fun x => xs x ++ xs' x) (rs ++ rs') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons f t e hf _ ih => exact ELS.cons f _ (fun x => by simp [e x]) hf ih

theorem els_rot {c : ℝ} {xs : Bool → List (PE L)} {rs : List (ROrig L)} (h : ELS c xs rs)
    {gs : Bool → List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LS 1 gs gs') :
    ELS c (fun x => (xs x).map (rotE (gs x) gs'))
      (rs.map fun r => { r with fam := r.fam.rotate gs' }) := by
  induction h with
  | nil e => exact ELS.nil fun x => by simp [e x]
  | @cons xs0 r rs0 f t e hf _ ih =>
    refine ELS.cons (r := { r with fam := r.fam.rotate gs' })
      (fun x j => Prefix.scale ((j.2.1.factorial : ℝ)⁻¹)
        ((Prefix.layer (gs x) [f x j.1] j.2.1).getD j.2.2.val (dT false)))
      (fun x => (t x).map (rotE (gs x) gs')) (fun x => ?_) (fun j => ?_) ih
    · rw [e x]; rfl
    · obtain ⟨i, m, pp⟩ := j
      have hl := ls_layer hg (ls_single (hf i)) m
      exact regS_scale (hl.get pp.val pp.2) _ rfl

theorem els_zipWith {c : ℝ} {xs : Bool → List (Prefix.Regular L)} {ys : List (RT L)}
    (h : LS c xs ys)
    (E : Bool → Prefix.Regular L → RT L → PE L) (g : RT L → ROrig L)
    (hent : ∀ (f : Bool → Prefix.Regular L) (y : RT L), RegS c f y →
      ∃ F : Bool → (g y).fam.idx → Prefix.Regular L, (∀ x, E x (f x) y = ⟨g y, F x⟩) ∧
        ∀ j, RegS c (fun x => F x j) ((g y).fam.term j)) :
    ELS c (fun x => List.zipWith (E x) (xs x) ys) (ys.map g) := by
  induction h with
  | nil e => exact ELS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    obtain ⟨F, hF, hFr⟩ := hent hd _ hh
    exact ELS.cons F (fun x => List.zipWith (E x) (t x) _) (fun x => by simp [e x, hF x]) hFr ih

theorem els_lookup {c : ℝ} {xs : Bool → List (PE L)} {rs : List (ROrig L)} (h : ELS c xs rs) :
    ∀ (p : ℕ) (hp : p < rs.length) (j : (rs[p]).fam.idx),
      RegS c (fun x => lookup (xs x) p rs[p] j) (rs[p].fam.term j) := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 r rs0 f t e hf _ ih =>
    intro p hp j
    cases p with
    | zero =>
      have e2 : (fun x => lookup (xs0 x) 0 r j) = fun x => f x j :=
        funext fun x => by rw [e x]; exact lookup_zero _ _ _ j
      exact e2 ▸ hf j
    | succ p =>
      have hp' : p < rs0.length := by simpa using hp
      have e2 : (fun x => lookup (xs0 x) (p + 1) (rs0[p]'hp') j) =
          fun x => lookup (t x) p (rs0[p]'hp') j :=
        funext fun x => by rw [e x]; exact lookup_succ _ _ _ _ _
      exact e2 ▸ ih p hp' j

theorem elS (h : HS t ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ k, ELS t (fun x => OLev (prunOLY χ n N mask γ (ω x) o L k)) (yPrun N mask o L k)
  | 0 => by
    have hl : LS t (fun x => (Prefix.leaves γ (ω x) o L).filter fun a => !mask (o + a.visit.lo))
        ((rLeaves L).filter fun a => !mask (o + a.visit.lo)) :=
      ls_filter (ls_leaves h γ o L) (fun a y ha => by simp [(sk_eq_iff.mp ha).2.1])
    refine (els_zipWith hl (fun _ => entryOf (fun x => ⟨0, x, SFam.ofList [x]⟩)
      (fun y => ⟨0, y, RFam.ofList [y]⟩) (fun _ _ h => FIso.ofList (lsk_single h)))
      (fun y => ⟨0, y, RFam.ofList [y]⟩) ?_).congr fun x => ?_
    · intro f y hf
      refine ⟨fun x _ => f x, fun x => ?_, fun j => ?_⟩
      · simp only [entryOf, hf.1 x, ↓reduceDIte]
        congr 1
        funext j
        obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact ev_ofList _ _
      · obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact hf
    · exact (olev_ofMap _ _ _ _ _ _ _ _).symm
  | k + 1 => by
    have ih := elS h χ n N mask γ o k
    have hr := runS_run h χ n N mask γ o (L := L) k
    obtain ⟨hgs, hoff, -⟩ := adv_dataS h χ n o N (k + 1) hr
    refine (els_append (els_rot ih hgs) (els_zipWith hoff (fun x => entryOf
      (fun a => ⟨k + 1, Prefix.residual χ n (ω x) o a, SFam.integral
        (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
        (Prefix.residual χ n (ω x) o a)⟩)
      (fun y => ⟨k + 1, y, RFam.integral (yGens (k + 1) (yRun N mask o L k)) y⟩)
      (fun a y hay => FIso.integral (x := Prefix.residual χ n (ω x) o a) (hgs.lsk x) hay))
      (fun y => ⟨k + 1, y, RFam.integral (yGens (k + 1) (yRun N mask o L k)) y⟩) ?_)).congr
      fun x => ?_
    · intro f y hf
      refine ⟨fun x j => (SFam.integral
        (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
        (Prefix.residual χ n (ω x) o (f x))).term ((FIso.integral (x := Prefix.residual χ n (ω x) o (f x)) (hgs.lsk x) (hf.1 x)).e.symm j),
        fun x => ?_, fun j => ?_⟩
      · simp only [entryOf, hf.1 x, ↓reduceDIte]
      · obtain ⟨m, pp⟩ := j
        have hl := ls_layer hgs (ls_single (regS_residual h χ n o hf)) m
        have e2 : (fun x => (SFam.integral
            (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
            (Prefix.residual χ n (ω x) o (f x))).term
              ((FIso.integral (x := Prefix.residual χ n (ω x) o (f x)) (hgs.lsk x) (hf.1 x)).e.symm ⟨m, pp⟩)) =
            fun x => Prefix.scale (((m + 1).factorial : ℝ)⁻¹)
              ((Prefix.layer (Prefix.generators χ n (ω x) o (k + 1)
                (Prefix.run χ n N mask γ (ω x) o L k)) [Prefix.residual χ n (ω x) o (f x)] m).getD
                pp.val (dT false)) := funext fun x => ev_integral _ _ m pp
        rw [e2]
        exact regS_scale (hl.get pp.val pp.2) _ rfl
    · show _ = OLev (OL.append _ _)
      rw [olev_append]
      congr 1
      · exact (olev_mapRot _ _).symm
      · exact (olev_ofMap _ _ _ _ _ _ _ _).symm

end PendS

/-! ## The operators of the start -/

section Vals
variable {t : ℝ} {ω : Bool → Disorder} (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
  (o : ℤ) (L : ℕ)

theorem posS (h : HS t ω) (i : PosIdxR (sOutYm P μ o L)) :
    (posTermYm P n μ (ω true) o L i).value = (t : ℂ) • (posTermYm P n μ (ω false) o L i).value := by
  have hr := runS_run h P.χ n (K P) μ P.γ o (L := L) (K P)
  have hg := hr.diag.get i.1.val (by simp [sOutYm, yOut])
  have e : ∀ x, posTermYm P n μ (ω x) o L i =
      ((Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).diagonal).getD i.1.val (dT false) :=
    fun x => getD_eq (Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).diagonal _
  rw [e true, e false]
  exact value_scl hg

theorem ordS (h : HS t ω) (i : OrdIdxR (sOutYm P μ o L)) :
    (ordTermYm P n μ (ω true) o L i).value = (t : ℂ) • (ordTermYm P n μ (ω false) o L i).value := by
  have hr := runS_run h P.χ n (K P) μ P.γ o (L := L) (K P)
  obtain ⟨j, hj⟩ := i
  rcases j with p | j
  · have hg := hr.reg.get p.val (by simpa [sOutYm, yOut] using p.2)
    have e : ∀ x, ordTermYm P n μ (ω x) o L ⟨Sum.inl p, hj⟩ =
        ((Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).regular).getD p.val (dT false) :=
      fun x => (ev_add_inl _ _ p).trans (ev_ofList _ p)
    rw [e true, e false]
    exact value_scl hg
  · have hg := tailS h P.χ n (K P) μ P.γ o (K P) j
    exact value_scl (f := fun x => (ordTermYm P n μ (ω x) o L ⟨Sum.inr j, hj⟩))
      (y := (rTailFam (yRun (K P) μ o L (K P)).tail).term j) hg

theorem pendS (h : HS t ω) (q : PendIdxR (sOrigsYm P μ o L)) :
    (pendTermYm P n μ (ω true) o L q).value = (t : ℂ) • (pendTermYm P n μ (ω false) o L q).value := by
  obtain ⟨r, j, hj⟩ := q
  have hl := els_lookup (elS h P.χ n (K P) μ P.γ o (L := L) (K P)) r.val r.2 j
  have e : ∀ x, pendTermYm P n μ (ω x) o L ⟨r, j, hj⟩ =
      lookup (OLev (prunOLY P.χ n (K P) μ P.γ (ω x) o L (K P))) r.val
        ((sOrigsYm P μ o L).get r) j :=
    fun x => lookup_get (prunOLY P.χ n (K P) μ P.γ (ω x) o L (K P)) (origIdxYm P n μ (ω x) o L r) j
  rw [e true, e false]
  exact value_scl hl

theorem US (h : HS t ω) :
    ((outYm P n μ (ω true) o L).U : Op L) = (outYm P n μ (ω false) o L).U :=
  (runS_run h P.χ n (K P) μ P.γ o (L := L) (K P)).U

theorem bareS (h : HS t ω) (b : Fin L ⊕ Fin (L + 1)) :
    bareTerm (ω true) o b = (t : ℂ) • bareTerm (ω false) o b := by
  rw [h.eq]
  rcases b with i | k
  · ext s u
    simp only [bareTerm, Matrix.diagonal_apply, Matrix.smul_apply]
    split_ifs
    · simp [field, smulD]; ring
    · simp
  · ext s u
    simp only [bareTerm, Matrix.diagonal_apply, Matrix.smul_apply]
    split_ifs
    · simp [bond, smulD]; ring
    · simp

/-- The start at two dilated samples, at the same parameters. -/
theorem startScl (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) {t : ℝ} (ht : 0 < t) :
    SclRel t (fstartY P n μ ω o L plus) (fstartY P n μ (smulD t ω) o L plus) := by
  have h : HS t (fun b => bif b then smulD t ω else ω) := ⟨ht, rfl⟩
  refine ⟨isoStart P n μ ω (smulD t ω) o L plus, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    show atomOpYm P n μ (smulD t ω) o L j = (t : ℂ) • atomOpYm P n μ ω o L j
    rcases j with b | i
    · exact bareS (ω := fun b => bif b then smulD t ω else ω) o L h b
    · exact posS (ω := fun b => bif b then smulD t ω else ω) P n μ o L h i.1
  · intro i
    exact ordS (ω := fun b => bif b then smulD t ω else ω) P n μ o L h i.1
  · intro q
    exact pendS (ω := fun b => bif b then smulD t ω else ω) P n μ o L h q.1
  · intro c
    rfl
  · exact Subtype.ext (US (ω := fun b => bif b then smulD t ω else ω) P n μ o L h)

end Vals

end QRGLScl.StartAux

namespace QRGLScl

/-- **START.** The canonical start at `ω` and at `t ω` are `SclRel t`-related. -/
theorem sclStart (F : QPRun.RuleFam) (γ : ℝ) : QRGLScl.SclStartStmt F γ := by
  intro L μ ω t ht
  have key := StartAux.startScl (F.P γ) (F.n γ) μ ω 0 L (F.plus L) ht
  rw [QPMRStart.fstartY_rq (F.Pr γ ω) (F.P γ).rq,
    QPMRStart.fstartY_rq (F.Pr γ (smulD t ω)) (F.P γ).rq]
  exact key

end QRGLScl

