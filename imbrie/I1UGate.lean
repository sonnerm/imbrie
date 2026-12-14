import imbrie.I1UCtx
import imbrie.I1WRun
import imbrie.I1OpPhys
import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FEmbZ
import imbrie.I1FRun

/-!
# I1UGate: the slice gate of `𝔚` controls every block form (worker T4, task T4-1, part 2)

Source: `formal_run.md` (FR) 5.2 l.465–486 (`χ_B = ϑ(𝖲_B)`, the sum over "any complete family"),
`i1_structure.md` (IS) 4.3 (G), Lemma Ctx; the interface's clause (b8) `I1FRun.GateOK` (every block
form of the PHYSICAL table, atomic projectors on `Op L`); the completed run's gate
`I1WRun.birthGate` (slices of the WORKING-frame birth matrix `RS.birthOp` at the contexts of
`(S ∖ B) ∩ Λ`, `I1WRun.gateOf`). Log: `I1U_log.md` §2.

* `atomic_conj`, `isRes_conj`, `ctxConj`: conjugation by a unitary of `c` carries a block form over
  `(B, c)` to one of the conjugated operator with the same eigenvalues.
* `ZForm`: a block form whose contexts are the `Z` basis of `c` (`zproj`); `ZForm.ctlConj`:
  conjugation by a unitary on `S` that commutes with every `Z_i`, `i ∈ c` (a controlled rotation)
  keeps the `Z` contexts and conjugates each block by its compression (`compress_unitary`).
* `eq_sum_slice`, **`sliceZForm`**: an operator on `S` that commutes with every `Z_i`, `i ∈ S ∖ B`,
  is the sum of its slices at the contexts of `S ∖ B` (`ctxOut`), so it has a block form whose
  eigenvalues are exactly `I1WRun.lam` (the eigenvalues `𝔚` reads).
* `CtxSplit V B S`: the frame is `V = W₁ W₂ W₃`, `W₁` a unitary on `S` commuting with the `Z_i` of
  `S ∖ B`, `W₂` a unitary on `S ∖ B`, `W₃` a unitary off `S` (the form of the Lean frame at a birth
  of an admissible history: `I1U_log.md` §2.3).
* **`gateOK_phys`** (Lemma Ctx in the `Op L` form, with the frame): for `K` Hermitian, on `S`,
  diagonal on `S ∖ B`, and a frame `V` with `CtxSplit`, the core `(B, S, V^*KV, g, ϑ(𝖲(K)))` with the
  slice gate of the working matrix `K` satisfies (b8): EVERY block form of the physical table has
  the same `𝖲`.
* **`b8_birth`**: (b8) for a birth of `wRun`: the core with the physical table
  `phys Z (birthOp Z C B)`, `g_B`, `χ_B` of `birthGate`, under the hypotheses (H1)–(H5) named there.
-/

set_option autoImplicit false

noncomputable section

namespace I1UGate

open Matrix MBL I1FTens I1FCalc I1FEmb I1FEmbZ I1FRun I1UCtx
open ImbrieModel PX.PW PX.RS I1WRun

variable {L : ℕ}

/-- `W` is unitary (both identities). -/
def IsU (W : Op L) : Prop := star W * W = 1 ∧ W * star W = 1

theorem isU_one : IsU (1 : Op L) := ⟨by rw [star_one, one_mul], by rw [star_one, one_mul]⟩

theorem loc_star {n : Finset (Fin L)} {W : Op L} (h : Loc n W) : Loc n (star W) := by
  rw [star_eq_conjTranspose]
  exact h.conjTranspose

/-! ## Conjugation by a unitary of a set of sites -/

/-- A rank-one projector on `n` stays one under conjugation by a unitary of `n`. -/
theorem atomic_conj {n : Finset (Fin L)} {F W : Op L} (hF : Atomic n F) (hW : Loc n W)
    (hU : IsU W) : Atomic n (star W * F * W) where
  herm := by rw [star_mul, star_mul, star_star, hF.herm, mul_assoc]
  idem := by
    calc star W * F * W * (star W * F * W) = star W * F * (W * star W) * F * W := by
          simp only [mul_assoc]
      _ = star W * F * W := by rw [hU.2, mul_one, mul_assoc (star W) F F, hF.idem]
  ne := by
    intro h
    apply hF.ne
    calc F = W * star W * F * (W * star W) := by rw [hU.2, one_mul, mul_one]
      _ = W * (star W * F * W) * star W := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  loc := ((loc_star hW).mul hF.loc).mul hW
  min A hA := by
    obtain ⟨c, hc⟩ := hF.min (W * A * star W) ((hW.mul hA).mul (loc_star hW))
    refine ⟨c, ?_⟩
    calc star W * F * W * A * (star W * F * W) = star W * (F * (W * A * star W) * F) * W := by
          simp only [mul_assoc]
      _ = c • (star W * F * W) := by rw [hc, mul_smul_comm, smul_mul_assoc]

/-- A complete family of orthogonal idempotents stays one under conjugation by a unitary. -/
theorem isRes_conj {ι : Type*} [Fintype ι] {Q : ι → Op L} (hQ : IsRes Q) {W : Op L}
    (hU : IsU W) : IsRes (fun i => star W * Q i * W) where
  idem i := by
    show star W * Q i * W * (star W * Q i * W) = star W * Q i * W
    calc star W * Q i * W * (star W * Q i * W) = star W * Q i * (W * star W) * Q i * W := by
          simp only [mul_assoc]
      _ = star W * Q i * W := by rw [hU.2, mul_one, mul_assoc (star W) (Q i) (Q i), hQ.idem]
  orth i j h := by
    show star W * Q i * W * (star W * Q j * W) = 0
    calc star W * Q i * W * (star W * Q j * W) = star W * Q i * (W * star W) * Q j * W := by
          simp only [mul_assoc]
      _ = 0 := by
          rw [hU.2, mul_one, mul_assoc (star W) (Q i) (Q j), hQ.orth i j h, mul_zero, zero_mul]
  sum := by
    show ∑ i, star W * Q i * W = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.sum, mul_one, hU.1]

/-- A block form of `K` is one of every operator equal to `K` (same eigenvalues). -/
def castBF {B c : Finset (Fin L)} {K K' : Op L} (h : K = K') (bf : BlockForm B c K) :
    BlockForm B c K' :=
  { E := bf.E, F := bf.F, lam := bf.lam, E_atomic := bf.E_atomic, E_res := bf.E_res,
    F_atomic := bf.F_atomic, F_res := bf.F_res, eq := by rw [← h]; exact bf.eq }

/-- **Transport by a unitary of the contexts**: `W^* K W` has the block form with contexts
`W^* E_y W` and the same blocks. -/
def ctxConj {B c : Finset (Fin L)} {K W : Op L} (bf : BlockForm B c K) (hd : Disjoint B c)
    (hW : Loc c W) (hU : IsU W) : BlockForm B c (star W * K * W) where
  E y := star W * bf.E y * W
  F := bf.F
  lam := bf.lam
  E_atomic y := atomic_conj (bf.E_atomic y) hW hU
  E_res := isRes_conj bf.E_res hU
  F_atomic := bf.F_atomic
  F_res := bf.F_res
  eq := by
    conv_lhs => rw [bf.eq]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : Commute (bf.F y a) (star W) := (bf.F_atomic y a).loc.commute (loc_star hW) hd
    rw [mul_smul_comm, smul_mul_assoc]
    apply congrArg ((bf.lam y a : ℂ) • ·)
    rw [← mul_assoc (star W), ← h2.eq]
    simp only [mul_assoc]

/-! ## Block forms with the `Z` basis as contexts, and controlled rotations -/

/-- A block form whose contexts are the `Z` basis of `c`. -/
structure ZForm (B c : Finset (Fin L)) (K : Op L) where
  F : Cfg c → Cfg B → Op L
  lam : Cfg c → Cfg B → ℝ
  F_atomic : ∀ y a, Atomic B (F y a)
  F_res : ∀ y, IsRes (F y)
  eq : K = ∑ y, ∑ a, (lam y a : ℂ) • (F y a * zproj c y)

/-- The block form of a `ZForm`. -/
def ZForm.toBF {B c : Finset (Fin L)} {K : Op L} (z : ZForm B c K) : BlockForm B c K where
  E := zproj c
  F := z.F
  lam := z.lam
  E_atomic := atomic_zproj c
  E_res := zproj_isRes c
  F_atomic := z.F_atomic
  F_res := z.F_res
  eq := z.eq

/-- **The compression of a controlled unitary** at a `Z` context is a unitary of `B`. -/
theorem compress_unitary {B c : Finset (Fin L)} {W : Op L} (hU : IsU W) (hW : Loc (c ∪ B) W)
    (hWZ : ∀ i ∈ c, Commute W (Zs i)) (hd : Disjoint B c) (y : Cfg c) :
    ∃ u : Op L, Loc B u ∧ IsU u ∧ W * zproj c y = zproj c y * u ∧
      star W * zproj c y = zproj c y * star u ∧ Commute (zproj c y) u ∧
      Commute (zproj c y) (star u) := by
  have hP := atomic_zproj c y
  obtain ⟨u, hu, he, hc⟩ := hP.compress hW hd.symm
  have hWP : Commute W (zproj c y) := commute_zproj hWZ y
  have h1 : W * zproj c y = zproj c y * u := by
    calc W * zproj c y = zproj c y * W := hWP.eq
      _ = zproj c y * zproj c y * W := by rw [hP.idem]
      _ = zproj c y * W * zproj c y := by rw [mul_assoc (zproj c y) W, hWP.eq, ← mul_assoc]
      _ = zproj c y * u := he
  have hcs : Commute (zproj c y) (star u) := by
    have := hc.star_star
    rwa [hP.herm] at this
  have hWs : Commute (star W) (zproj c y) := by
    have := hWP.star_star
    rwa [hP.herm] at this
  have h2 : star W * zproj c y = zproj c y * star u := by
    have h3 := congrArg star h1
    rw [star_mul, star_mul, hP.herm] at h3
    rw [hWs.eq, h3, ← hcs.eq]
  have hu1 : star u * u = 1 := by
    have h3 : zproj c y * (star u * u - 1) = 0 := by
      have h4 : zproj c y = zproj c y * (star u * u) := by
        calc zproj c y = star W * W * zproj c y := by rw [hU.1, one_mul]
          _ = star W * (zproj c y * u) := by rw [mul_assoc, h1]
          _ = zproj c y * star u * u := by rw [← mul_assoc, h2]
          _ = zproj c y * (star u * u) := mul_assoc _ _ _
      rw [mul_sub, mul_one, ← h4, sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_atomic_mul hP (((loc_star hu).mul hu).sub (loc_one B)) hd h3)
  have hu2 : u * star u = 1 := by
    have h3 : zproj c y * (u * star u - 1) = 0 := by
      have h4 : zproj c y = zproj c y * (u * star u) := by
        calc zproj c y = W * star W * zproj c y := by rw [hU.2, one_mul]
          _ = W * (zproj c y * star u) := by rw [mul_assoc, h2]
          _ = zproj c y * u * star u := by rw [← mul_assoc, h1]
          _ = zproj c y * (u * star u) := mul_assoc _ _ _
      rw [mul_sub, mul_one, ← h4, sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_atomic_mul hP ((hu.mul (loc_star hu)).sub (loc_one B)) hd h3)
  exact ⟨u, hu, ⟨hu1, hu2⟩, h1, h2, hc, hcs⟩

/-- **Transport by a controlled rotation**: if `W` is a unitary on `c ∪ B` commuting with every
`Z_i`, `i ∈ c`, then `W^* K W` has a `Z`-context block form with the same eigenvalues. -/
theorem ZForm.ctlConj {B c : Finset (Fin L)} {K W : Op L} (z : ZForm B c K) (hd : Disjoint B c)
    (hU : IsU W) (hW : Loc (c ∪ B) W) (hWZ : ∀ i ∈ c, Commute W (Zs i)) :
    ∃ z' : ZForm B c (star W * K * W), z'.lam = z.lam := by
  choose u hu hUu h1 h2 hc hcs using compress_unitary hU hW hWZ hd
  have hWP : ∀ y, Commute W (zproj c y) := fun y => commute_zproj hWZ y
  refine ⟨⟨fun y a => star (u y) * z.F y a * u y, z.lam,
    fun y a => atomic_conj (z.F_atomic y a) (hu y) (hUu y),
    fun y => isRes_conj (z.F_res y) (hUu y), ?_⟩, rfl⟩
  conv_lhs => rw [z.eq]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  apply congrArg ((z.lam y a : ℂ) • ·)
  have hFP : Commute (z.F y a) (zproj c y) :=
    (z.F_atomic y a).loc.commute (atomic_zproj c y).loc hd
  have hcomm : Commute (zproj c y) (star (u y) * z.F y a * u y) :=
    ((hcs y).mul_right hFP.symm).mul_right (hc y)
  calc star W * (z.F y a * zproj c y) * W
      = star W * z.F y a * (zproj c y * W) := by simp only [mul_assoc]
    _ = star W * z.F y a * (zproj c y * u y) := by rw [← (hWP y).eq, h1 y]
    _ = star W * (zproj c y * z.F y a) * u y := by rw [← hFP.eq]; simp only [mul_assoc]
    _ = zproj c y * star (u y) * z.F y a * u y := by rw [← mul_assoc, h2 y]
    _ = star (u y) * z.F y a * u y * zproj c y := by rw [← hcomm.eq]; simp only [mul_assoc]

/-! ## The slices of an operator diagonal on its context -/

theorem slice_herm {B : Finset (Fin L)} {K : Op L} (hK : K.IsHermitian)
    (e : BHFibers.Outside B) : (BHFibers.slice B K e).IsHermitian :=
  hK.submatrix _

/-- `𝔚`'s eigenvalues `lam` are Mathlib's eigenvalues of the slice. -/
theorem lam_eq_eig {B S : Finset (Fin L)} {K : Op L} (hK : K.IsHermitian) (y : Cfg (S \ B)) :
    lam K B S y = (slice_herm hK (ctxOut B S y)).eigenvalues := by
  unfold lam
  simp only [slice_herm hK (ctxOut B S y), ↓reduceDIte]

/-- The configuration `σ` on `B`, the context `y = t|_{S∖B}` on `S ∖ B`, `0` off `S`, is `u` on `S`
and `0` off `S` when `u` agrees with `t` off `B`. -/
theorem labels_symm_ctx {B S : Finset (Fin L)} (hBS : B ⊆ S) {u t : Config L}
    (hu : ∀ j, j ∉ B → u j = t j) :
    (BHFibers.labels B).symm (rs B u, ctxOut B S (rs (S \ B) t)) = ov Sᶜ 0 u := by
  funext j
  simp only [BHFibers.labels, Equiv.piEquivPiSubtypeProd_symm_apply, ctxOut, rs, ov,
    Finset.mem_compl, Finset.mem_sdiff]
  by_cases hjB : j ∈ B
  · have hjS : j ∈ S := hBS hjB
    simp [hjB, hjS]
  · by_cases hjS : j ∈ S
    · simp [hjB, hjS, hu j hjB]
    · simp [hjB, hjS]

/-- An entry of a slice at its own context is an entry of the operator (`K` on `S`). -/
theorem slice_ctx_apply {B S : Finset (Fin L)} (hBS : B ⊆ S) {K : Op L} (hKS : Loc S K)
    {s t : Config L} (hst : ∀ j, j ∉ B → s j = t j) :
    BHFibers.slice B K (ctxOut B S (rs (S \ B) t)) (rs B s) (rs B t) = K s t := by
  unfold BHFibers.slice
  rw [Matrix.submatrix_apply, labels_symm_ctx hBS hst, labels_symm_ctx hBS (fun _ _ => rfl)]
  exact hKS.entry_ov Sᶜ disjoint_compl_right 0 s t
    (fun j hj => hst j (fun hjB => (Finset.mem_compl.mp hj) (hBS hjB)))

/-- **An operator on `S`, diagonal on `S ∖ B`, is the sum of its slices**:
`K = Σ_y K^{(y)} ⊗ |y⟩⟨y|`, `K^{(y)}` the slice at the context `y` of `S ∖ B`. -/
theorem eq_sum_slice {B S : Finset (Fin L)} (hBS : B ⊆ S) {K : Op L} (hKS : Loc S K)
    (hKZ : ∀ i ∈ S \ B, Commute K (Zs i)) :
    K = ∑ y : Cfg (S \ B), emb B (BHFibers.slice B K (ctxOut B S y)) * zproj (S \ B) y := by
  ext s t
  rw [Matrix.sum_apply]
  have hterm : ∀ y : Cfg (S \ B),
      (emb B (BHFibers.slice B K (ctxOut B S y)) * zproj (S \ B) y) s t =
        if rs (S \ B) t = y then emb B (BHFibers.slice B K (ctxOut B S y)) s t else 0 := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · rw [zproj_apply]
      by_cases h : rs (S \ B) t = y
      · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h, mul_one]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, mul_zero]
    · intro u _ hu
      rw [zproj_apply, ite_eq_right (fun h' => hu h'.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hterm]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), emb_apply]
  by_cases hst : ∀ j, j ∉ B → s j = t j
  · rw [ite_eq_left hst, slice_ctx_apply hBS hKS hst]
  · rw [ite_eq_right hst]
    obtain ⟨j, hjB, hne⟩ : ∃ j, j ∉ B ∧ s j ≠ t j := by
      by_contra hc
      exact hst fun j hj => by_contra fun hne => hc ⟨j, hj, hne⟩
    by_cases hjS : j ∈ S
    · exact entry_eq_zero_of_commute_Zs (hKZ j (Finset.mem_sdiff.mpr ⟨hjS, hjB⟩)) hne
    · exact hKS.entry_zero hjS hne

/-- **The slices are a block form**: a Hermitian operator on `S` diagonal on `S ∖ B` has a
`Z`-context block form over `(B, S ∖ B)` whose eigenvalues are exactly the `lam` of `𝔚`. -/
theorem sliceZForm {B S : Finset (Fin L)} (hBS : B ⊆ S) {K : Op L} (hK : K.IsHermitian)
    (hKS : Loc S K) (hKZ : ∀ i ∈ S \ B, Commute K (Zs i)) :
    ∃ z : ZForm B (S \ B) K, z.lam = lam K B S := by
  refine ⟨⟨fun y a => emb B (colQ ((slice_herm hK (ctxOut B S y)).eigenvectorUnitary :
      Matrix (Cfg B) (Cfg B) ℂ) a), lam K B S,
    fun y a => atomic_emb_colQ B (slice_herm hK (ctxOut B S y)).eigenvectorUnitary.2 a,
    fun y => ?_, ?_⟩, rfl⟩
  · have h := colQ_isRes (slice_herm hK (ctxOut B S y)).eigenvectorUnitary.2
    exact ⟨fun a => by rw [emb_mul, h.idem], fun a b hab => by rw [emb_mul, h.orth a b hab, emb_zero],
      by rw [← emb_sum, h.sum, emb_one]⟩
  · conv_lhs => rw [eq_sum_slice hBS hKS hKZ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lam_eq_eig hK y]
    conv_lhs => rw [← resOp_canQ (slice_herm hK (ctxOut B S y))]
    simp only [resOp, canQ, emb_sum, emb_smul, Finset.sum_mul, smul_mul_assoc]

/-! ## (b8) for the physical table -/

/-- **The frame at a birth** splits as `V = W₁ W₂ W₃`: `W₁` a unitary on `S` that commutes with every
`Z_i`, `i ∈ S ∖ B` (the rotations of the cores absorbed into `B`, controlled by their contexts),
`W₂` a unitary on `S ∖ B` (the gates of the cores and free sites of the context), `W₃` a unitary
off `S` (the rest). -/
def CtxSplit (V : Op L) (B S : Finset (Fin L)) : Prop :=
  ∃ W₁ W₂ W₃ : Op L, V = W₁ * W₂ * W₃ ∧ IsU W₁ ∧ Loc S W₁ ∧ (∀ i ∈ S \ B, Commute W₁ (Zs i)) ∧
    IsU W₂ ∧ Loc (S \ B) W₂ ∧ IsU W₃ ∧ Loc Sᶜ W₃

/-- **Lemma Ctx with the frame (T4-1).** Let `K` (the working-frame table) be Hermitian, supported on
`S ⊇ B`, and diagonal on `S ∖ B`; let the frame `V` split as `CtxSplit`. Then the core with the
physical table `V^* K V` and the gate `ϑ(𝖲)` computed from the slices of `K` at the contexts of
`S ∖ B` satisfies (b8): every block form of `V^* K V` over `(B, S ∖ B)` has the same `𝖲`. -/
theorem gateOK_phys (par : I1FRun.Params) {B S : Finset (Fin L)} {K V : Op L} (g : ℝ) (hBS : B ⊆ S)
    (hK : K.IsHermitian) (hKS : Loc S K) (hKZ : ∀ i ∈ S \ B, Commute K (Zs i))
    (hV : CtxSplit V B S) :
    GateOK par ⟨B, S, star V * K * V, g, par.ϑ (gSum K B S g)⟩ := by
  obtain ⟨W₁, W₂, W₃, rfl, hU₁, hL₁, hZ₁, hU₂, hL₂, hU₃, hL₃⟩ := hV
  have hd : Disjoint B (S \ B) := Finset.disjoint_sdiff
  have hL₁' : Loc ((S \ B) ∪ B) W₁ := by rw [Finset.sdiff_union_of_subset hBS]; exact hL₁
  obtain ⟨z0, hz0⟩ := sliceZForm hBS hK hKS hKZ
  obtain ⟨z1, hz1⟩ := z0.ctlConj hd hU₁ hL₁' hZ₁
  have hL₂S : Loc S W₂ := hL₂.mono Finset.sdiff_subset
  have hloc : Loc S (star W₂ * (star W₁ * K * W₁) * W₂) :=
    ((loc_star hL₂S).mul (((loc_star hL₁).mul hKS).mul hL₁)).mul hL₂S
  have hc3 : Commute W₃ (star W₂ * (star W₁ * K * W₁) * W₂) :=
    hL₃.commute hloc disjoint_compl_left
  have h3 : star (W₁ * W₂ * W₃) * K * (W₁ * W₂ * W₃) = star W₂ * (star W₁ * K * W₁) * W₂ := by
    calc star (W₁ * W₂ * W₃) * K * (W₁ * W₂ * W₃)
        = star W₃ * (star W₂ * (star W₁ * K * W₁) * W₂) * W₃ := by
          simp only [star_mul, mul_assoc]
      _ = star W₃ * W₃ * (star W₂ * (star W₁ * K * W₁) * W₂) := by
          rw [mul_assoc (star W₃) _ W₃, ← hc3.eq, ← mul_assoc]
      _ = star W₂ * (star W₁ * K * W₁) * W₂ := by rw [hU₃.1, one_mul]
  refine gateOK_of_one par _ hd (castBF h3.symm (ctxConj z1.toBF hd hL₂ hU₂)) ?_
  show par.ϑ (gSum K B S g) = par.ϑ (I1Gate.gateSum (pGate B (S \ B)) g z1.lam)
  rw [hz1, hz0]
  rfl

/-- **(b8) at a birth of `𝔚`.** For a birth `q = (C, B, S)` read on the state `Z` after the
completed weak pass: the core with `B ∩ Λ`, `S ∩ Λ`, the physical table `S_Z^* K_B S_Z`
(`K_B = RS.birthOp`, the assigned atoms and pending records), and `(χ_B, g_B) = birthGate` satisfies
`GateOK`, provided
(H1) `B ∩ Λ ⊆ S ∩ Λ`; (H2) `K_B` Hermitian; (H3) `K_B` supported on `S ∩ Λ`; (H4) `K_B` commutes
with `Z_i` for `i ∈ (S ∖ B) ∩ Λ` (the working frame is diagonal on the context); (H5) the frame
`S_Z` splits (`CtxSplit`). -/
theorem b8_birth (par : I1FRun.Params) (W : WPar) (hϑ : par.ϑ = W.ϑ) (ω : Disorder) (o : ℤ)
    (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv) (hBS : clip L q.2.1 ⊆ clip L q.2.2)
    (hK : (birthOp W.P Z q.1 q.2.1).IsHermitian)
    (hKS : Loc (clip L q.2.2) (birthOp W.P Z q.1 q.2.1))
    (hKZ : ∀ i ∈ clip L q.2.2 \ clip L q.2.1, Commute (birthOp W.P Z q.1 q.2.1) (Zs i))
    (hV : CtxSplit (Z.st.S : Op L) (clip L q.2.1) (clip L q.2.2)) :
    GateOK par ⟨clip L q.2.1, clip L q.2.2, I1OpPhys.phys Z.st (birthOp W.P Z q.1 q.2.1),
      (birthGate W ω o Z q).2, (birthGate W ω o Z q).1⟩ := by
  have h := gateOK_phys par (gB W ω o L Z.st.k q.2.2) hBS hK hKS hKZ hV
  rw [hϑ] at h
  exact h

end I1UGate
