import imbrie.QPBXEncFRun
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QPBXEncFChk · truth check of the encoder inequality `QPBXEncF.EncMassStmt` (L1)

Round of 2026-12-08, truth check of L1 of `BX_workorder11_enccf.md`; log `QP_ENCFCHK_log.md`.

**The escape family** `escT p X xs` (`xs` a duplicate-free list of sites, `p` the plus label,
`X` an opaque leaf): one nested shell per site `x ∈ xs`, each labelled on its own window `{x}`
with the diagonal label pair `(z, z)`, `z x ≠ p x`; no `conj`, no connector, one opaque leaf at the
bottom. It is a labelling of the expression `escE X xs` under `stdPlanC` (`escT_mem`), and for the
leaf `E_{u₀ v₀}` it is NONVANISHING (`lEvalC_escT_ne`).

* **Lower bound over ALL guides** (`costF_escT_ge`, `labF_escT_ge`): `labF ≥ |xs|`. Every site of
  `xs` must be flipped once in the running label before its shell's slot, and a port pays at
  least one window bit per flipped site. The default guide attains it, so `labF = |xs|`
  (`labF_escT_le`).
* **Paid masses** (`termMassF_escE_le`, `liveMassF_escE`, `seedF_escT_le`, `facF_escT`):
  `termMassF ≤ 2` (the root, fresh, and the terminal shell), `liveMassF = 0` with no births,
  `seedF ≤ 1`, `facF = 0`.
* **Headline** (`encMass_fails_term_side`): for all `Ce Cb` there is a member of the family with
  `labF > Ce (term + live + seed) + Cb (facF + 1)`. The L1 inequality is FALSE ON THE TERM SIDE.
  The mechanism: a non-fresh, non-terminal shell pays only its reborn sites, so its window is paid
  by nobody when it is not inside the window of its exposed ancestor ("escape"). The run excludes
  the family only if exposed windows nest; this is not proved anywhere (log §3).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXM QPBXW QPT2Cat QPT2Code QPBXT

namespace QPBXEncFChk

open QPBXEncF QPBXTC QPBXTC.CLEx

variable {L : ℕ}

/-! ## 1. Generic window arithmetic of `flF` -/

/-- **A slot pays at least its entry port and its child.** -/
theorem slotF_ge (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    QPBXFlow.hullLen (chargeOf r W (if o then T' else T)) +
        QPBXFlow.winL (inner (if h : W.Nonempty then W.min' h else c)
          (flipSet r (chargeOf r W (if o then T' else T)))).1 ≤
      QPBXFlow.winL (slotF o c r W T T' inner rows).1 := by
  unfold slotF
  simp only
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXLab.winF_node,
    QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXLab.winL_mk, winF_portOf]
  omega

/-- **A slot exactly**: entry port, child, exit port; and the label it leaves. -/
theorem slotF_eq (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    let ch1 := chargeOf r W (if o then T' else T)
    let c' := if h : W.Nonempty then W.min' h else c
    let kr := inner c' (flipSet r ch1)
    QPBXFlow.winL (slotF o c r W T T' inner rows).1 =
        QPBXFlow.hullLen ch1 + QPBXFlow.winL kr.1 +
          QPBXFlow.hullLen (chargeOf kr.2.2 W (if o then T else T')) ∧
      (slotF o c r W T T' inner rows).2.2 =
        flipSet kr.2.2 (chargeOf kr.2.2 W (if o then T else T')) := by
  intro ch1 c' kr
  simp only [ch1, c', kr]
  unfold slotF
  simp only [and_true]
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXLab.winF_node,
    QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXLab.winL_mk, winF_portOf, QPBXFlow.winL_cons,
    QPBXFlow.winL_nil, winF_portOf]
  omega

theorem chargeOf_empty (r : ℤ → Bool) (T : Finset ℤ) : chargeOf r ∅ T = ∅ := by
  simp [chargeOf]

theorem flipSet_empty (r : ℤ → Bool) : flipSet r ∅ = r := by
  funext x; simp [flipSet]

theorem img_empty' : img (∅ : Finset (Fin L)) = ∅ := by simp [img]

theorem hullLen_empty :QPBXFlow.hullLen (∅ : Finset ℤ) = 0 := by
  simp [QPBXFlow.hullLen]

/-- **A slot without sites is transparent**, whatever the orientation. -/
theorem slotF_nil' (o : Bool) (c : ℤ) (r : ℤ → Bool) (T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    QPBXFlow.winL (slotF o c r ∅ T T' inner rows).1 = QPBXFlow.winL (inner c r).1 ∧
      (slotF o c r ∅ T T' inner rows).2.2 = (inner c r).2.2 := by
  obtain ⟨h1, h2⟩ := slotF_eq o c r ∅ T T' inner rows
  simp only [chargeOf_empty, flipSet_empty, hullLen_empty, Finset.not_nonempty_empty, dite_false,
    zero_add, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The visiting order of a word without colleagues. -/
theorem topoF_one (e : Fin 1 → Fin 1 → Bool) (a : Fin 1 → ℤ) : topoF e a = [0] := by
  unfold topoF
  simp only [topoAux, List.finRange, List.ofFn_succ, List.ofFn_zero]
  cases h : e 0 0 <;> simp [h, pickMin]

/-- **A word without colleagues and with an empty seed slot**: exactly its seed's child. -/
theorem flF_word0 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) (cc : ℝ) (z0 z0' : Config L) (a0 : LEx L) (S : Fin 0 → Finset (Fin L))
    (z z' : Fin 0 → Config L) (as : Fin 0 → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    ∃ c' : ℤ,
      QPBXFlow.winL (flF plusAt val keep U g (.word cc ∅ z0 z0' a0 0 S z z' as) pos c r).1 =
        QPBXFlow.winL (flF plusAt val keep U g a0 (pos ++ [0]) c' r).1 ∧
      (flF plusAt val keep U g (.word cc ∅ z0 z0' a0 0 S z z' as) pos c r).2.2 =
        (flF plusAt val keep U g a0 (pos ++ [0]) c' r).2.2 := by
  rw [flF]
  simp only [topoF_one, QPBXLab.spineO, hdrF, List.ofFn_zero, List.nil_append, List.append_nil,
    Fin.cases_zero, img_empty']
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXLab.winF_node, add_zero,
    (slotF_nil' _ _ _ _ _ _ _).1, (slotF_nil' _ _ _ _ _ _ _).2]
  exact ⟨_, by simp, rfl⟩

/-- **A shell node is its slot** (no `conj` ports). -/
theorem flF_unShell (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) (σ : SInfo L) (cc : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ)
    (cs : Fin n → TEx L) (S : Finset (Fin L)) (z z' : Config L) (a : LEx L) (pos : List ℕ) (c : ℤ)
    (r : ℤ → Bool) :
    flF plusAt val keep U g (.un (.shell σ cc κ n cs) S z z' a) pos c r =
      slotF (g.ori pos) c r (img S) (tgt S z (plusAt σ.clock)) (tgt S z' (plusAt σ.clock))
        (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
        (nodeRows plusAt val keep (.shell σ cc κ n cs) z z') := by
  rw [flF]; rfl

/-- The charge of a one-site slot whose target is its site. -/
theorem chargeOf_single (r : ℤ → Bool) (a : ℤ) :
    chargeOf r {a} {a} = if r a = true then ∅ else {a} := by
  ext x
  by_cases ha : r a = true <;> simp [chargeOf, ha] <;> intro hx <;> subst hx <;> simp_all

theorem hullLen_chargeOf_single (r : ℤ → Bool) (a : ℤ) :
    QPBXFlow.hullLen (chargeOf r {a} {a}) = if r a = true then 0 else 1 := by
  rw [chargeOf_single]
  split_ifs <;> simp [QPBXFlow.hullLen]

theorem flipSet_chargeOf_single (r : ℤ → Bool) (a b : ℤ) (h : b ≠ a) :
    flipSet r (chargeOf r {a} {a}) b = r b := by
  rw [chargeOf_single]
  split_ifs <;> simp [flipSet, h]

/-! ## 2. The escape family -/

/-- The flipped bit. -/
def nb (b : Fin 2) : Fin 2 := 1 - b

theorem nb_ne (b : Fin 2) : nb b ≠ b := by
  fin_cases b <;> decide

/-- The tag of the escape shell at site `x` (clock `0`, window `{x}`). -/
def σE (x : Fin L) : SInfo L := ⟨0, .base, 0, 1, {x}, [], ∅⟩

/-- Its label: the flip of the plus label at `x`, `0` elsewhere (a label of `labs {x}`). -/
def labE (p : Config L) (x : Fin L) : Config L := fun s => if s = x then nb (p x) else 0

/-- The unit kernel. -/
def κ1 : Config L → Config L → ℝ := fun _ _ => 1

/-- **The escape expression**: one shell per site of `xs`, nested, over the leaf `X`. -/
def escE (X : Op L) : List (Fin L) → CEx L
  | [] => .leaf .start X
  | x :: xs => .shell (σE x) 1 κ1 (escE X xs) 0 (fun k => k.elim0) (fun k => k.elim0)

/-- **The escape term**: the labelling of `escE X xs` with the label pair `(labE p x, labE p x)` at
every shell. -/
def escT (p : Config L) (X : Op L) : List (Fin L) → CLEx L
  | [] => .opq (.leaf .start X)
  | x :: xs => .shell (σE x) 1 κ1 {x} (labE p x) (labE p x) (escT p X xs) 0 (fun k => k.elim0)
      (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)

theorem tgt_labE (p : Config L) (x : Fin L) : tgt {x} (labE p x) p = {((x : ℕ) : ℤ)} := by
  have hf : (({x} : Finset (Fin L)).filter fun s => labE p x s ≠ p s) = {x} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    simp only [labE, ite_true]
    exact nb_ne _
  rw [tgt, hf]; simp [img]

/-- The sites of `xs` whose running label is still `false`. -/
def cnt (r : ℤ → Bool) (xs : List (Fin L)) : ℕ :=
  (xs.filter fun x : Fin L => !r ((x.val : ℕ) : ℤ)).length

theorem cnt_congr (r r' : ℤ → Bool) (xs : List (Fin L))
    (h : ∀ x ∈ xs, r ((x.val : ℕ) : ℤ) = r' ((x.val : ℕ) : ℤ)) :
    cnt r xs = cnt r' xs := by
  unfold cnt
  congr 1
  exact List.filter_congr fun x hx => by rw [h x hx]

theorem cnt_cons (r : ℤ → Bool) (x : Fin L) (xs : List (Fin L)) :
    cnt r (x :: xs) = (if r ((x : ℕ) : ℤ) = true then 0 else 1) + cnt r xs := by
  unfold cnt
  by_cases h : r ((x : ℕ) : ℤ) = true
  · simp [h]
  · simp [h]
    omega

/-- **The lower bound, for every guide**: the window of pass 1 on the escape term is at least the
number of its sites whose running label must still be flipped. -/
theorem flF_escT_ge (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (X : Op L) :
    ∀ xs : List (Fin L), xs.Nodup → ∀ (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      cnt r xs ≤ QPBXFlow.winL (flF plusAt val keep U g (toL (escT p X xs)) pos c r).1
  | [], _, _, _, r => by simp [cnt]
  | x :: xs, hnd, pos, c, r => by
      have hx : x ∉ xs := (List.nodup_cons.1 hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.1 hnd).2
      obtain ⟨c', h1, -⟩ := flF_word0 plusAt val keep U g 1 0 0
        (.un (.shell (σE x) 1 κ1 0 fun k => k.elim0) {x} (labE p x) (labE p x) (toL (escT p X xs)))
        (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => toL (k.elim0)) pos c r
      have e : toL (escT p X (x :: xs)) = .word 1 ∅ 0 0
          (.un (.shell (σE x) 1 κ1 0 fun k => k.elim0) {x} (labE p x) (labE p x) (toL (escT p X xs)))
          0 (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => toL (k.elim0)) := by
        simp only [escT, toL]
      have hI : img ({x} : Finset (Fin L)) = {((x : ℕ) : ℤ)} := by simp [img]
      rw [e, h1, flF_unShell, hp, tgt_labE, hI]
      have hs := slotF_ge (g.ori (pos ++ [0])) c' r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)}
        {((x : ℕ) : ℤ)}
        (fun c'' r'' => flF plusAt val keep U g (toL (escT p X xs)) (pos ++ [0] ++ [0]) c'' r'')
        (nodeRows plusAt val keep (.shell (σE x) 1 κ1 0 fun k => k.elim0) (labE p x) (labE p x))
      rw [ite_self, hullLen_chargeOf_single] at hs
      refine le_trans ?_ hs
      have ih := flF_escT_ge plusAt p hp val keep U g X xs hnd' (pos ++ [0] ++ [0])
        (if h : ({((x : ℕ) : ℤ)} : Finset ℤ).Nonempty then ({((x : ℕ) : ℤ)} : Finset ℤ).min' h else c')
        (flipSet r (chargeOf r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)}))
      rw [cnt_congr _ r xs fun y hy => flipSet_chargeOf_single r _ _ (fun h => hx (by
        have : y = x := Fin.ext (by exact_mod_cast h)
        exact this ▸ hy))] at ih
      rw [cnt_cons]
      omega

theorem cnt_false (xs : List (Fin L)) : cnt (fun _ => false) xs = xs.length := by
  simp [cnt]

/-- **The window of EVERY guide on the escape term is at least `|xs|`.** -/
theorem costF_escT_ge (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (X : Op L) (xs : List (Fin L))
    (hnd : xs.Nodup) (g : Gd) : xs.length ≤ costF plusAt val keep q (toL (escT p X xs)) g := by
  have := flF_escT_ge plusAt p hp val keep (usubF (toL (escT p X xs))) g X xs hnd [] q
    fun _ => false
  rw [cnt_false] at this
  exact this

/-- **`labF` of the escape term is at least `|xs|`** (a lower bound over all guides). -/
theorem labF_escT_ge (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (X : Op L) (xs : List (Fin L))
    (hnd : xs.Nodup) : xs.length ≤ labF plusAt val keep q (toL (escT p X xs)) := by
  rw [← costF_gOpt]
  exact costF_escT_ge plusAt p hp val keep q X xs hnd _

/-- The running label after the escape term: `true` on the sites of `xs`. -/
def setL (r : ℤ → Bool) (xs : List (Fin L)) : ℤ → Bool :=
  fun z => r z || decide (∃ x ∈ xs, ((x.val : ℕ) : ℤ) = z)

/-- **The default guide pays exactly the flips** (an upper bound, used to check the repair). -/
theorem flF_escT_default (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (X : Op L) :
    ∀ xs : List (Fin L), xs.Nodup → ∀ (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flF plusAt val keep U default (toL (escT p X xs)) pos c r).1 = cnt r xs ∧
        (flF plusAt val keep U default (toL (escT p X xs)) pos c r).2.2 = setL r xs
  | [], _, pos, c, r => by
      have hch : (default : Gd).chI pos = ∅ := rfl
      simp only [escT, toL, CEx.toT, flF, hch, Finset.empty_inter, flipSet_empty]
      refine ⟨by rw [QPBXFlow.winL_cons, QPBXFlow.winL_nil, winF_portOf]; simp [cnt,
        QPBXFlow.hullLen], by funext z; simp [setL]⟩
  | x :: xs, hnd, pos, c, r => by
      have hx : x ∉ xs := (List.nodup_cons.1 hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.1 hnd).2
      obtain ⟨c', h1, h2⟩ := flF_word0 plusAt val keep U default 1 0 0
        (.un (.shell (σE x) 1 κ1 0 fun k => k.elim0) {x} (labE p x) (labE p x) (toL (escT p X xs)))
        (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => toL (k.elim0)) pos c r
      have e : toL (escT p X (x :: xs)) = .word 1 ∅ 0 0
          (.un (.shell (σE x) 1 κ1 0 fun k => k.elim0) {x} (labE p x) (labE p x) (toL (escT p X xs)))
          0 (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => toL (k.elim0)) := by
        simp only [escT, toL]
      have hI : img ({x} : Finset (Fin L)) = {((x : ℕ) : ℤ)} := by simp [img]
      have ho : (default : Gd).ori (pos ++ [0]) = false := rfl
      rw [e, h1, h2, flF_unShell, hp, tgt_labE, hI, ho]
      obtain ⟨hs1, hs2⟩ := slotF_eq false c' r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)}
        (fun c'' r'' => flF plusAt val keep U default (toL (escT p X xs)) (pos ++ [0] ++ [0]) c'' r'')
        (nodeRows plusAt val keep (.shell (σE x) 1 κ1 0 fun k => k.elim0) (labE p x) (labE p x))
      have ih := flF_escT_default plusAt p hp val keep U X xs hnd' (pos ++ [0] ++ [0])
        (if h : ({((x : ℕ) : ℤ)} : Finset ℤ).Nonempty then ({((x : ℕ) : ℤ)} : Finset ℤ).min' h else c')
        (flipSet r (chargeOf r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)}))
      simp only [Bool.false_eq_true, ite_false] at hs1 hs2
      have hne : ∀ y ∈ xs, ((y.val : ℕ) : ℤ) ≠ ((x : ℕ) : ℤ) := fun y hy h => hx (by
        have : y = x := Fin.ext (by exact_mod_cast h)
        exact this ▸ hy)
      have hxt : setL (flipSet r (chargeOf r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)})) xs ((x : ℕ) : ℤ) =
          true := by
        simp only [setL, Bool.or_eq_true, decide_eq_true_eq]
        left
        rw [chargeOf_single]
        by_cases h : r ((x : ℕ) : ℤ) = true <;> simp [flipSet, h]
      have hch2 : chargeOf (setL (flipSet r (chargeOf r {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)})) xs)
          {((x : ℕ) : ℤ)} {((x : ℕ) : ℤ)} = ∅ := by
        rw [chargeOf_single, hxt]
        rfl
      rw [ih.2, hch2] at hs1 hs2
      refine ⟨?_, ?_⟩
      · rw [hs1, ih.1, hullLen_empty, hullLen_chargeOf_single, cnt_cons,
          cnt_congr _ r xs fun y hy => flipSet_chargeOf_single r _ _ (hne y hy)]
        omega
      · rw [hs2, flipSet_empty]
        funext z
        by_cases hz : z = ((x : ℕ) : ℤ)
        · subst hz
          rw [hxt]
          simp [setL]
        · simp only [setL, List.mem_cons, exists_eq_or_imp]
          rw [chargeOf_single]
          by_cases h : r ((x : ℕ) : ℤ) = true <;> simp [flipSet, h, hz, Ne.symm hz]

/-- **`labF` of the escape term is exactly `|xs|`** (with `labF_escT_ge`). -/
theorem labF_escT_le (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (X : Op L) (xs : List (Fin L))
    (hnd : xs.Nodup) : labF plusAt val keep q (toL (escT p X xs)) ≤ xs.length := by
  have h := labF_le_costF plusAt val keep q (toL (escT p X xs)) default
  rw [costF, (flF_escT_default plusAt p hp val keep _ X xs hnd [] q fun _ => false).1,
    cnt_false] at h
  exact h

/-! ## 3. The paid masses of the escape term -/

theorem nSh_escE (cut : Note L → Bool) (X : Op L) :
    ∀ xs : List (Fin L), QPBXTCSel.nSh cut (escE X xs) = xs.length
  | [] => rfl
  | x :: xs => by
      simp only [escE, QPBXTCSel.nSh, nSh_escE cut X xs, Finset.univ_eq_empty, Finset.sum_empty,
        List.length_cons]
      omega

/-- Below the root only the terminal shell pays (`1` if there is a shell, else `0`). -/
theorem termMassF_escE_false (cut : Note L → Bool) (X : Op L) :
    ∀ xs : List (Fin L), termMassF cut false (escE X xs) = if xs = [] then 0 else 1
  | [] => rfl
  | x :: xs => by
      simp only [escE, termMassF, termMassF_escE_false cut X xs, nSh_escE, σE,
        Finset.univ_eq_empty, Finset.sum_empty, Bool.false_or, Finset.card_singleton,
        reduceCtorEq, ite_false, add_zero]
      cases xs <;> simp

/-- **TERM-MASS-F of the escape expression is at most `2`** (root and terminal shell). -/
theorem termMassF_escE_le (cut : Note L → Bool) (X : Op L) (xs : List (Fin L)) :
    termMassF cut true (escE X xs) ≤ 2 := by
  cases xs with
  | nil => simp [escE, termMassF]
  | cons x xs =>
      simp only [escE, termMassF, termMassF_escE_false, σE, Finset.univ_eq_empty,
        Finset.sum_empty, Bool.true_or, ite_true, Finset.card_singleton, add_zero]
      split_ifs <;> omega

/-- **LIVE-MASS-F with no births is `0`** (the escape term has no `conj`). -/
theorem liveMassF_escE (cut : Note L → Bool) (X : Op L) (b : ℕ) (xs : List (Fin L)) :
    liveMassF cut (fun _ _ => ∅) true b (escE X xs) = 0 :=
  liveMassF_empty cut true b _

theorem facF_escT (p : Config L) (X : Op L) : ∀ xs : List (Fin L), facF (toL (escT p X xs)) = 0
  | [] => rfl
  | x :: xs => by
      simp only [escT, toL, facF, facF_escT p X xs, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]

theorem teval_leaf (X : Op L) : TEx.teval (.leaf .start X) = X := by
  simp [TEx.teval, TEx.forget, Ex.eval]

/-- **The opaque footprint is that of the leaf.** -/
theorem seedF_escT (p : Config L) (X : Op L) (U : Finset ℤ) :
    ∀ xs : List (Fin L), seedF U (toL (escT p X xs)) = (U ∩ ndS X).card
  | [] => by simp [escT, toL, seedF, CEx.toT, teval_leaf]
  | x :: xs => by
      simp only [escT, toL, seedF, seedF_escT p X U xs, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]

/-! ## 4. The escape term is a nonvanishing labelling of the escape expression -/

/-- The all-flipped configuration. -/
def u0 (p : Config L) : Config L := fun s => nb (p s)

/-- The same with the plus label at the spare site `y`. -/
def v0 (p : Config L) (y : Fin L) : Config L := fun s => if s = y then p s else nb (p s)

/-- **The leaf**: the matrix unit at `(u₀, v₀)`. -/
def Eleaf (p : Config L) (y : Fin L) : Op L :=
  Matrix.of fun u v => if u = u0 p ∧ v = v0 p y then 1 else 0

theorem u0_ne_v0 (p : Config L) (y : Fin L) : u0 p ≠ v0 p y := by
  intro h
  have := congrFun h y
  simp only [u0, v0, ite_true] at this
  exact nb_ne _ this

theorem cmp_single_apply (x : Fin L) (z : Config L) (M : Op L) (u v : Config L)
    (hu : u x = z x) (hv : v x = z x) : QPBXW.cmp {x} z z M u v = M u v := by
  have hau : QPBXW.Agree {x} z u := fun s hs => by rw [Finset.mem_singleton.1 hs]; exact hu
  have hav : QPBXW.Agree {x} z v := fun s hs => by rw [Finset.mem_singleton.1 hs]; exact hv
  simp [QPBXW.cmp, QPBXW.proj, Matrix.diagonal_mul, Matrix.mul_diagonal, hau, hav]

/-- **One escape level**: the `(u₀, v₀)` and `(v₀, u₀)` entries. -/
theorem lEvalC_escT_cons (p : Config L) (y : Fin L) (X : Op L) (x : Fin L) (xs : List (Fin L))
    (hxy : x ≠ y) :
    lEvalC (escT p X (x :: xs)) (u0 p) (v0 p y) =
        (1 / 2 : ℂ) * (lEvalC (escT p X xs) (u0 p) (v0 p y) -
          star (lEvalC (escT p X xs) (v0 p y) (u0 p))) ∧
      lEvalC (escT p X (x :: xs)) (v0 p y) (u0 p) =
        (1 / 2 : ℂ) * (lEvalC (escT p X xs) (v0 p y) (u0 p) -
          star (lEvalC (escT p X xs) (u0 p) (v0 p y))) := by
  have hu : u0 p x = labE p x x := by simp [u0, labE]
  have hv : v0 p y x = labE p x x := by simp [v0, labE, hxy]
  simp only [escT, lEvalC, QPBXMono.shellHom, AddMonoidHom.mk'_apply, PX.antisym,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, κ1, cmp_single_apply x _ _ _ _ hu hv,
    cmp_single_apply x _ _ _ _ hv hu]
  simp only [Complex.ofReal_one, one_mul, and_self]

theorem lEvalC_escT_entry (p : Config L) (y : Fin L) :
    ∀ xs : List (Fin L), (∀ x ∈ xs, x ≠ y) → xs ≠ [] →
      lEvalC (escT p (Eleaf p y) xs) (u0 p) (v0 p y) = 1 / 2 ∧
        lEvalC (escT p (Eleaf p y) xs) (v0 p y) (u0 p) = -1 / 2
  | [], _, h => absurd rfl h
  | x :: xs, hy, _ => by
      have h := lEvalC_escT_cons p y (Eleaf p y) x xs (hy x List.mem_cons_self)
      rw [h.1, h.2]
      cases xs with
      | nil =>
          have hne := u0_ne_v0 p y
          simp [escT, lEvalC, CEx.ceval, CEx.toT, teval_leaf, Eleaf, hne, Ne.symm hne]
          norm_num
      | cons x' xs =>
          have ih := lEvalC_escT_entry p y (x' :: xs)
            (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (List.cons_ne_nil _ _)
          rw [ih.1, ih.2]
          constructor <;> norm_num

/-- **Every escape term with at least one shell is nonvanishing.** -/
theorem lEvalC_escT_ne (p : Config L) (y : Fin L) (xs : List (Fin L)) (hy : ∀ x ∈ xs, x ≠ y)
    (hne : xs ≠ []) : lEvalC (escT p (Eleaf p y) xs) ≠ 0 := by
  intro h
  have := (lEvalC_escT_entry p y xs hy hne).1
  rw [h] at this
  simp at this

theorem labE_mem (p : Config L) (x : Fin L) : labE p x ∈ labs ({x} : Finset (Fin L)) := by
  simp only [labs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  intro s hs
  simp [labE, hs]

/-- **The escape term is a labelling of the escape expression** under the canonical plan. -/
theorem escT_mem (cut : Note L → Bool) (p : Config L) (X : Op L) :
    ∀ xs : List (Fin L), escT p X xs ∈ labelingsC (stdPlanC cut) (escE X xs)
  | [] => by simp [escT, escE, labelingsC]
  | x :: xs => by
      simp only [escE, labelingsC, List.mem_flatMap, List.mem_map]
      refine ⟨(labE p x, labE p x), ?_, escT p X xs, escT_mem cut p X xs, Fin.elim0, ?_, ?_⟩
      · simp only [pairs, Finset.mem_toList, Finset.mem_product]
        exact ⟨labE_mem p x, labE_mem p x⟩
      · simp [choices]
      · simp only [escT]
        congr 1 <;> funext k <;> exact k.elim0

/-- The leaf changes only the spare site. -/
theorem ndS_Eleaf_sub (p : Config L) (y : Fin L) : ndS (Eleaf p y) ⊆ {((y : ℕ) : ℤ)} := by
  intro a ha
  rw [ndS] at ha
  simp [img] at ha
  obtain ⟨s, ⟨u, v, huv, hs⟩, rfl⟩ := ha
  have h : u = u0 p ∧ v = v0 p y := by
    by_contra hc
    exact huv (by simp [Eleaf, hc])
  obtain ⟨rfl, rfl⟩ := h
  by_cases hsy : s = y
  · rw [hsy]; simp
  · exact absurd (by simp [u0, v0, hsy]) hs

theorem seedF_escT_le (p : Config L) (y : Fin L) (U : Finset ℤ) (xs : List (Fin L)) :
    seedF U (toL (escT p (Eleaf p y) xs)) ≤ 1 := by
  rw [seedF_escT]
  calc (U ∩ ndS (Eleaf p y)).card ≤ ({((y : ℕ) : ℤ)} : Finset ℤ).card :=
        Finset.card_le_card (Finset.inter_subset_right.trans (ndS_Eleaf_sub p y))
    _ = 1 := Finset.card_singleton _

/-! ## 5. The headline -/

/-- The sites `0, …, k − 1` of a chain of `k + 1` sites (the last one is the spare site). -/
def xsK (k : ℕ) : List (Fin (k + 1)) := List.ofFn fun i : Fin k => Fin.castSucc i

theorem xsK_nodup (k : ℕ) : (xsK k).Nodup :=
  List.nodup_ofFn.2 fun _ _ h => Fin.castSucc_injective _ h

theorem xsK_length (k : ℕ) : (xsK k).length = k := List.length_ofFn

theorem xsK_ne_last (k : ℕ) : ∀ x ∈ xsK k, x ≠ Fin.last k := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Fin.castSucc_ne_last i

/-- **The encoder inequality L1 is false on the term side (headline).** For all constants
`Ce`, `Cb` there is a chain length `k` such that, for every constant plus label `p`, every cut and
every row data, the escape term over `k + 1` sites is a nonvanishing labelling (under `stdPlanC`)
of the escape expression, and its `labF` exceeds `Ce · (termMassF + liveMassF + seedF) +
Cb · (facF + 1)`, the right-hand side of `EncMassStmt` evaluated on this expression with no births
(`B = ∅`; the term has no `conj`). -/
theorem encMass_fails_at (Ce Cb : ℝ) (k : ℕ) (hk : 3 * |Ce| + |Cb| < k) :
    ∀ (p : Config (k + 1)) (plusAt : ℕ → Config (k + 1)), (∀ t, plusAt t = p) →
    ∀ (val : KRow → ℝ) (keep : SInfo (k + 1) → KRow → Bool) (q : ℤ) (cut : Note (k + 1) → Bool)
      (b : ℕ),
      escT p (Eleaf p (Fin.last k)) (xsK k) ∈
          labelingsC (stdPlanC cut) (escE (Eleaf p (Fin.last k)) (xsK k)) ∧
        lEvalC (escT p (Eleaf p (Fin.last k)) (xsK k)) ≠ 0 ∧
        Ce * ((termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) +
            (liveMassF cut (fun _ _ => ∅) true b (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) +
            (seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
              (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ)) +
          Cb * ((facF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ) + 1) <
        (labF plusAt val keep q (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ) := by
  intro p plusAt hp val keep q cut b
  have hk1 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  have hne : xsK k ≠ [] := by
    intro h
    have := xsK_length k
    rw [h] at this
    simp at this
    omega
  refine ⟨escT_mem cut p _ _, lEvalC_escT_ne p _ _ (xsK_ne_last k) hne, ?_⟩
  have hl := labF_escT_ge plusAt p hp val keep q (Eleaf p (Fin.last k)) (xsK k) (xsK_nodup k)
  rw [xsK_length] at hl
  have ht := termMassF_escE_le cut (Eleaf p (Fin.last k)) (xsK k)
  have hs := seedF_escT_le p (Fin.last k) (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
    (xsK k)
  rw [liveMassF_escE, facF_escT]
  have ht' : ((termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast ht
  have hs' : ((seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
      (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hs
  have hl' : (k : ℝ) ≤ labF plusAt val keep q (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) := by
    exact_mod_cast hl
  have h0 : (0 : ℝ) ≤ (termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) := by
    positivity
  have h0' : (0 : ℝ) ≤ (seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
      (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ) := by positivity
  have hm : Ce * ((termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) + ((0 : ℕ) : ℝ) +
      (seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
        (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ)) ≤ |Ce| * 3 := by
    push_cast
    calc _ ≤ |Ce| * ((termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) + 0 +
          (seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
            (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self Ce) (by linarith)
      _ ≤ |Ce| * 3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg Ce)
  have hb : Cb * (((0 : ℕ) : ℝ) + 1) ≤ |Cb| := by simp [le_abs_self]
  linarith

/-- **Headline**: for all constants `Ce`, `Cb`, some member of the escape family violates the
L1 inequality on the term side (see `encMass_fails_at`). -/
theorem encMass_fails_term_side (Ce Cb : ℝ) : ∃ k : ℕ,
    ∀ (p : Config (k + 1)) (plusAt : ℕ → Config (k + 1)), (∀ t, plusAt t = p) →
    ∀ (val : KRow → ℝ) (keep : SInfo (k + 1) → KRow → Bool) (q : ℤ) (cut : Note (k + 1) → Bool)
      (b : ℕ),
      escT p (Eleaf p (Fin.last k)) (xsK k) ∈
          labelingsC (stdPlanC cut) (escE (Eleaf p (Fin.last k)) (xsK k)) ∧
        lEvalC (escT p (Eleaf p (Fin.last k)) (xsK k)) ≠ 0 ∧
        Ce * ((termMassF cut true (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) +
            (liveMassF cut (fun _ _ => ∅) true b (escE (Eleaf p (Fin.last k)) (xsK k)) : ℝ) +
            (seedF (usubF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))))
              (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ)) +
          Cb * ((facF (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ) + 1) <
        (labF plusAt val keep q (toL (escT p (Eleaf p (Fin.last k)) (xsK k))) : ℝ) := by
  refine ⟨⌈3 * |Ce| + |Cb|⌉₊ + 1, encMass_fails_at Ce Cb _ ?_⟩
  have := Nat.le_ceil (3 * |Ce| + |Cb|)
  push_cast
  linarith

end QPBXEncFChk
