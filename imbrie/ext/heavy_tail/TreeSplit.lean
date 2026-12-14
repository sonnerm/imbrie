import imbrie.ext.heavy_tail.TreeBase

/-!
# Exact splitting of an interval at a frozen interior site

If the interior site `c` is frozen, the interval Hamiltonian is a sum of two commuting pieces
on `[0, c]` and `[c, n)`, and the product of the two diagonalizers diagonalizes it. No error
is made. The dressed `σ^x` of the shared site is a product of a factor from each side.
-/

open MBL Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

variable [Site]

open WeakLink (Disorder law field bondVar ensembleCutLevel blockOp blockOp_siteOp
  blockOp_commute exists_embedding_eq Bounded)

omit [Site] in
theorem conj_of_commute {n : ℕ} {U X : Op n} (hU : U * star U = 1) (h : Commute U X) :
    U * X * star U = X := by
  rw [h.eq, mul_assoc, hU, mul_one]

omit [Site] in
theorem conj'_of_commute {n : ℕ} {U X : Op n} (hU : star U * U = 1) (h : Commute U X) :
    star U * X * U = X := by
  rw [mul_assoc, ← h.eq, ← mul_assoc, hU, one_mul]

omit [Site] in
theorem norm_mul_le_of {n : ℕ} {A B : Op n} {α β : ℝ} (hA : ‖A‖ ≤ α) (hB : ‖B‖ ≤ β)
    (hα : 0 ≤ α) : ‖A * B‖ ≤ α * β :=
  (norm_mul_le A B).trans (mul_le_mul hA hB (norm_nonneg _) hα)

omit [Site] in
theorem pauli_zero_mul_two : pauli 0 * pauli 2 = (-1 : ℂ) • (pauli 2 * pauli 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

omit [Site] in
theorem pauli_one_eq' : pauli 1 = Complex.I • (pauli 0 * pauli 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

theorem Fd_last (ω : Disorder) (o m k : ℕ) (h : k + 1 = m) :
    Fd ω o m true k = field ω (o + k) 0 := by
  unfold Fd
  simp [h]

theorem Fd_of_ne (ω : Disorder) (o m : ℕ) (fr : Bool) (k : ℕ) (h : k + 1 ≠ m) :
    Fd ω o m fr k = mag ω (o + k) := by
  unfold Fd
  simp [h]

omit [Site] in
theorem siteX_mul_siteZ {n : ℕ} (k : Fin n) :
    siteOp k (pauli 0) * siteOp k (pauli 2) = -(siteOp k (pauli 2) * siteOp k (pauli 0)) := by
  rw [MFI.siteOp_mul_siteOp, MFI.siteOp_mul_siteOp, pauli_zero_mul_two, Anderson.siteOp_smul]
  simp

omit [Site] in
theorem siteX_mul_self {n : ℕ} (k : Fin n) : siteOp k (pauli 0) * siteOp k (pauli 0) = 1 := by
  rw [MFI.siteOp_mul_siteOp, Anderson.pauli_mul_self, MFI.siteOp_one]

omit [Site] in
theorem star_siteZ {n : ℕ} (k : Fin n) : star (siteOp k (pauli 2)) = siteOp k (pauli 2) := by
  rw [Anderson.star_siteOp, Anderson.star_pauli]

omit [Site] in
/-- A unitary commuting with `σ^z_k` dresses `σ^x_k` into `σ^x_k` times an operator that
commutes with `σ^z_k`. -/
theorem commute_x_lbit {n : ℕ} (U : Matrix.unitaryGroup (Config n) ℂ) (k : Fin n)
    (h : Commute (U : Op n) (siteOp k (pauli 2))) :
    Commute (siteOp k (pauli 0) * lbit U k 0) (siteOp k (pauli 2)) := by
  have hs : Commute (star (U : Op n)) (siteOp k (pauli 2)) := by
    simpa [star_siteZ] using h.star_star
  have hXZ := siteX_mul_siteZ k
  have h1 : lbit U k 0 * siteOp k (pauli 2) = -(siteOp k (pauli 2) * lbit U k 0) := by
    unfold lbit
    calc star (U : Op n) * siteOp k (pauli 0) * (U : Op n) * siteOp k (pauli 2)
        = star (U : Op n) * siteOp k (pauli 0) * ((U : Op n) * siteOp k (pauli 2)) := by
          rw [mul_assoc]
      _ = star (U : Op n) * siteOp k (pauli 0) * (siteOp k (pauli 2) * (U : Op n)) := by
          rw [h.eq]
      _ = star (U : Op n) * (siteOp k (pauli 0) * siteOp k (pauli 2)) * (U : Op n) := by
          simp only [mul_assoc]
      _ = -(star (U : Op n) * siteOp k (pauli 2) * siteOp k (pauli 0) * (U : Op n)) := by
          rw [hXZ]
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(siteOp k (pauli 2) * star (U : Op n) * siteOp k (pauli 0) * (U : Op n)) := by
          rw [hs.eq]
      _ = _ := by simp only [mul_assoc]
  change siteOp k (pauli 0) * lbit U k 0 * siteOp k (pauli 2) =
    siteOp k (pauli 2) * (siteOp k (pauli 0) * lbit U k 0)
  calc siteOp k (pauli 0) * lbit U k 0 * siteOp k (pauli 2)
      = siteOp k (pauli 0) * (lbit U k 0 * siteOp k (pauli 2)) := mul_assoc _ _ _
    _ = -(siteOp k (pauli 0) * siteOp k (pauli 2)) * lbit U k 0 := by
        rw [h1]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = siteOp k (pauli 2) * siteOp k (pauli 0) * lbit U k 0 := by rw [hXZ, neg_neg]
    _ = _ := mul_assoc _ _ _

omit [Site] in
/-- Dressed operators at a site other than `k` commute with `σ^z_k` if the unitary does. -/
theorem commute_lbit_z {n : ℕ} (U : Matrix.unitaryGroup (Config n) ℂ) (k x : Fin n) (a : Fin 3)
    (hx : x ≠ k) (h : Commute (U : Op n) (siteOp k (pauli 2))) :
    Commute (lbit U x a) (siteOp k (pauli 2)) := by
  have hs : Commute (star (U : Op n)) (siteOp k (pauli 2)) := by
    simpa [star_siteZ] using h.star_star
  unfold lbit
  exact (hs.mul_left (Anderson.siteOp_commute hx _ _)).mul_left h

/-- The interval Hamiltonian splits at a frozen interior site. -/
theorem hamI_split (ω : Disorder) (o n c : ℕ) (fl fr : Bool) (N : ℕ) (hc0 : 0 < c)
    (hcn : c + 1 < n) (hfz : frz N (bondVar ω (o + c)))
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c) :
    hamI ω o n fl fr N =
      blockOp cL iL (hamI ω o (cL.blocksFun iL) fl true N) +
      blockOp cR iR (hamI ω (o + c) (cR.blocksFun iR) true fr N) -
      siteT n (fun _ => field ω (o + c) 0) c := by
  have eL : chain (cL.blocksFun iL) (fun j => if j = c then field ω (o + c) 0 else Fd ω o n fr j)
      (Ad ω o) (Bd ω o n fl fr N) = isingI ω o (cL.blocksFun iL) fl true N := by
    unfold isingI
    refine chain_congr _ (fun k hk => ?_) (fun _ _ => rfl) (fun k hk => ?_)
    · rw [hLw] at hk
      by_cases h : k = c
      · subst h
        rw [Fd_last ω o _ k hLw.symm]
        simp only [↓reduceIte]
      · rw [Fd_of_ne ω o _ true k (by omega), Fd_of_ne ω o n fr k (by omega)]
        simp only [h, ↓reduceIte]
    · rw [hLw] at hk
      by_cases h : k = c
      · subst h
        rw [Bd_of_Fz (Or.inr (Or.inr hfz)), Bd_of_Fz (Or.inr (Or.inl ⟨hLw.symm, rfl⟩))]
      · have hiff : Fz ω o n fl fr N k ↔ Fz ω o (cL.blocksFun iL) fl true N k := by
          unfold Fz
          constructor
          · rintro (⟨a, b⟩ | ⟨a, _⟩ | f)
            · exact Or.inl ⟨a, b⟩
            · omega
            · exact Or.inr (Or.inr f)
          · rintro (⟨a, b⟩ | ⟨a, _⟩ | f)
            · exact Or.inl ⟨a, b⟩
            · omega
            · exact Or.inr (Or.inr f)
        by_cases hz : Fz ω o n fl fr N k
        · rw [Bd_of_Fz hz, Bd_of_Fz (hiff.mp hz)]
        · rw [Bd_of_not_Fz hz, Bd_of_not_Fz (fun h' => hz (hiff.mpr h'))]
  have eR : chain (cR.blocksFun iR) (fun j => Fd ω o n fr (c + j)) (fun j => Ad ω o (c + j))
      (fun j => Bd ω o n fl fr N (c + j)) = isingI ω (o + c) (cR.blocksFun iR) true fr N := by
    unfold isingI
    refine chain_congr _ (fun k hk => ?_) (fun k _ => ?_) (fun k hk => ?_)
    · rw [hRw] at hk
      have h1 : (c + k + 1 = n) ↔ (k + 1 = n - c) := by omega
      unfold Fd
      rw [hRw, ← Nat.add_assoc]
      simp only [h1]
    · unfold Ad
      rw [Nat.add_assoc]
    · rw [hRw] at hk
      by_cases h : k = 0
      · subst h
        rw [Bd_of_Fz (Or.inr (Or.inr (by simpa using hfz))), Bd_of_Fz (Or.inl ⟨rfl, rfl⟩)]
      · have hiff : Fz ω o n fl fr N (c + k) ↔ Fz ω (o + c) (cR.blocksFun iR) true fr N k := by
          unfold Fz
          rw [← Nat.add_assoc]
          constructor
          · rintro (⟨a, _⟩ | ⟨a, b⟩ | f)
            · omega
            · exact Or.inr (Or.inl ⟨by omega, b⟩)
            · exact Or.inr (Or.inr f)
          · rintro (⟨a, _⟩ | ⟨a, b⟩ | f)
            · exact absurd a h
            · exact Or.inr (Or.inl ⟨by omega, b⟩)
            · exact Or.inr (Or.inr f)
        by_cases hz : Fz ω o n fl fr N (c + k)
        · rw [Bd_of_Fz hz, Bd_of_Fz (hiff.mp hz)]
        · rw [Bd_of_not_Fz hz, Bd_of_not_Fz (fun h' => hz (hiff.mpr h')), Nat.add_assoc]
  have hs := chain_split n c hcn (Fd ω o n fr) (Ad ω o) (Bd ω o n fl fr N) (field ω (o + c) 0)
    cL iL hL0 hLw cR iR hR0 hRw
  rw [eL, eR] at hs
  have hx := Site.background.interval_split (bondVar ω) o n c fl fr N hc0 hcn hfz
    cL iL hL0 hLw cR iR hR0 hRw
  unfold hamI
  rw [WeakLink.blockOp_add, WeakLink.blockOp_add]
  change isingI _ _ _ _ _ _ + _ = _
  rw [show isingI ω o n fl fr N = _ from hs]
  unfold extra
  rw [hx]
  abel

omit [Site] in
/-- Exact splitting at a frozen interior site. -/
theorem split_interval_basis_product {bad : ℕ → ℕ → Set Disorder} (ω : Disorder) (o n c : ℕ)
    (hc0 : 0 < c) (hcn : c+1 < n)
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c)
    {H : Op n} {HL : Op (cL.blocksFun iL)} {HR : Op (cR.blocksFun iR)}
    {mark left right : ℕ → Prop} (κ : ℝ)
    (hsplit : H = blockOp cL iL HL + blockOp cR iR HR - siteT n (fun _ => κ) c)
    (hleft : ∀ k, k < c → mark k → left k) (hright : ∀ k, c < k → mark k → right (k-c))
    (hlc : left c) (hrc : right 0)
    (hHL : ∀ k : Fin _, left k.val → Commute HL (siteOp k (pauli 2)))
    (hHR : ∀ k : Fin _, right k.val → Commute HR (siteOp k (pauli 2)))
    (UL : Matrix.unitaryGroup (Config (cL.blocksFun iL)) ℂ)
    (hUL : IntervalBasis bad ω o (cL.blocksFun iL) HL left (fun r => err r (cL.blocksFun iL)) UL)
    (UR : Matrix.unitaryGroup (Config (cR.blocksFun iR)) ℂ)
    (hUR : IntervalBasis bad ω (o + c) (cR.blocksFun iR) HR right (fun r => err r (cR.blocksFun iR)) UR) :
    IntervalBasis bad ω o n H mark (fun r => err r (n - 1))
      (blockUnit cL iL UL * blockUnit cR iR UR) := by
  classical
  obtain ⟨⟨dL, hdL⟩, hcL, haL⟩ := hUL
  obtain ⟨⟨dR, hdR⟩, hcR, haR⟩ := hUR
  -- the shared site
  obtain ⟨zc, hzc⟩ : ∃ z : Fin n, z.val = c := ⟨⟨c, by omega⟩, rfl⟩
  obtain ⟨kc, hkc⟩ : ∃ k : Fin (cL.blocksFun iL), k.val = c := ⟨⟨c, by rw [hLw]; omega⟩, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k : Fin (cR.blocksFun iR), k.val = 0 := ⟨⟨0, by rw [hRw]; omega⟩, rfl⟩
  have ekc : cL.embedding iL kc = zc := Fin.ext (by rw [Composition.coe_embedding, hL0]; omega)
  have ek0 : cR.embedding iR k0 = zc := Fin.ext (by rw [Composition.coe_embedding, hR0]; omega)
  have hLmem (j : Fin n) : cL.index j = iL ↔ j.val < c + 1 := by
    rw [index_eq_iff, hL0, hLw]; omega
  have hRmem (j : Fin n) : cR.index j = iR ↔ c ≤ j.val := by
    rw [index_eq_iff, hR0, hRw]
    have := j.isLt
    omega
  have hULz : Commute (UL : Op _) (siteOp kc (pauli 2)) :=
    hcL kc (hkc ▸ hlc)
  have hURz : Commute (UR : Op _) (siteOp k0 (pauli 2)) := hcR k0 (hk0 ▸ hrc)
  have hov (X : Op (cL.blocksFun iL)) (Y : Op (cR.blocksFun iR))
      (hX : Commute X (siteOp kc (pauli 2))) (hY : Commute Y (siteOp k0 (pauli 2))) :
      Commute (blockOp cL iL X) (blockOp cR iR Y) := by
    refine blockOp_commute_overlap cL iL cR iR X Y fun j hj hj' => ?_
    have hj1 := (hLmem j).mp hj
    have hj2 := (hRmem j).mp hj'
    have hjz : j = zc := Fin.ext (by omega)
    rw [hjz]
    constructor
    · rw [← ekc, ← blockOp_siteOp]; exact blockOp_commute_of cL iL hX
    · rw [← ek0, ← blockOp_siteOp]; exact blockOp_commute_of cR iR hY
  set P : Matrix.unitaryGroup (Config n) ℂ := blockUnit cL iL UL with hPdef
  set R : Matrix.unitaryGroup (Config n) ℂ := blockUnit cR iR UR with hRdef
  have hPc : (P : Op n) = blockOp cL iL (UL : Op _) := rfl
  have hRc : (R : Op n) = blockOp cR iR (UR : Op _) := rfl
  have hPP : (P : Op n) * star (P : Op n) = 1 := Unitary.coe_mul_star_self P
  have hPP' : star (P : Op n) * (P : Op n) = 1 := Unitary.coe_star_mul_self P
  have hRR : (R : Op n) * star (R : Op n) = 1 := Unitary.coe_mul_star_self R
  have hRR' : star (R : Op n) * (R : Op n) = 1 := Unitary.coe_star_mul_self R
  have hPz : Commute (P : Op n) (siteOp zc (pauli 2)) := by
    rw [hPc, ← ekc, ← blockOp_siteOp]; exact blockOp_commute_of cL iL hULz
  have hRz : Commute (R : Op n) (siteOp zc (pauli 2)) := by
    rw [hRc, ← ek0, ← blockOp_siteOp]; exact blockOp_commute_of cR iR hURz
  have hPout (y : Fin n) (hy : c < y.val) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
      Commute (P : Op n) (siteOp y Q) :=
    blockOp_commute_siteOp cL iL _ y Q (fun h => by have := (hLmem y).mp h; omega)
  have hRout (y : Fin n) (hy : y.val < c) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
      Commute (R : Op n) (siteOp y Q) :=
    blockOp_commute_siteOp cR iR _ y Q (fun h => by have := (hRmem y).mp h; omega)
  have hUc : ((P * R : Matrix.unitaryGroup (Config n) ℂ) : Op n) = (P : Op n) * (R : Op n) := rfl
  have hUs : star ((P : Op n) * (R : Op n)) = star (R : Op n) * star (P : Op n) := star_mul _ _
  have hUU' : star ((P : Op n) * (R : Op n)) * ((P : Op n) * (R : Op n)) = 1 := by
    rw [← hUc]; exact Unitary.coe_star_mul_self (P * R)
  have hUz : Commute ((P : Op n) * (R : Op n)) (siteOp zc (pauli 2)) := hPz.mul_left hRz
  -- the dressed operators of sites to the left and to the right of the shared site
  have hlbitL (xL : Fin (cL.blocksFun iL)) (a : Fin 3) (hx : xL ≠ kc) :
      lbit (P * R) (cL.embedding iL xL) a = blockOp cL iL (lbit UL xL a) := by
    have hcomm : Commute (R : Op n) (blockOp cL iL (lbit UL xL a)) :=
      (hov _ _ (commute_lbit_z UL kc xL a hx hULz) hURz).symm
    have h1 : star (P : Op n) * siteOp (cL.embedding iL xL) (pauli a) * (P : Op n) =
        blockOp cL iL (lbit UL xL a) := lbit_blockUnit cL iL UL xL a
    unfold lbit at h1 ⊢
    rw [hUc, hUs]
    calc star (R : Op n) * star (P : Op n) * siteOp (cL.embedding iL xL) (pauli a) *
          ((P : Op n) * (R : Op n))
        = star (R : Op n) * (star (P : Op n) * siteOp (cL.embedding iL xL) (pauli a) *
            (P : Op n)) * (R : Op n) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; exact conj'_of_commute hRR' hcomm
  have hlbitR (xR : Fin (cR.blocksFun iR)) (a : Fin 3) (hx : xR ≠ k0) :
      lbit (P * R) (cR.embedding iR xR) a = blockOp cR iR (lbit UR xR a) := by
    have hxv : c < (cR.embedding iR xR).val := by
      rw [Composition.coe_embedding, hR0]
      have : xR.val ≠ 0 := fun h => hx (Fin.ext (h.trans hk0.symm))
      omega
    have h1 : star (R : Op n) * siteOp (cR.embedding iR xR) (pauli a) * (R : Op n) =
        blockOp cR iR (lbit UR xR a) := lbit_blockUnit cR iR UR xR a
    unfold lbit at h1 ⊢
    rw [hUc, hUs]
    calc star (R : Op n) * star (P : Op n) * siteOp (cR.embedding iR xR) (pauli a) *
          ((P : Op n) * (R : Op n))
        = star (R : Op n) * (star (P : Op n) * siteOp (cR.embedding iR xR) (pauli a) *
            (P : Op n)) * (R : Op n) := by simp only [mul_assoc]
      _ = _ := by rw [conj'_of_commute hPP' (hPout _ hxv _), h1]
  refine ⟨?_, ?_, ?_⟩
  · -- diagonalization
    refine ⟨fun s => dL (WeakLink.blockRes cL iL s) + dR (WeakLink.blockRes cR iR s) -
      (κ : ℂ) * Anderson.zsign (s zc), ?_⟩
    have hKLz : Commute HL (siteOp kc (pauli 2)) :=
      hHL kc (hkc ▸ hlc)
    have hKRz : Commute HR (siteOp k0 (pauli 2)) :=
      hHR k0 (hk0 ▸ hrc)
    have h1 : (P : Op n) * (R : Op n) * blockOp cL iL HL *
        (star (R : Op n) * star (P : Op n)) =
        Matrix.diagonal (fun s => dL (WeakLink.blockRes cL iL s)) := by
      calc _ = (P : Op n) * ((R : Op n) * blockOp cL iL HL *
            star (R : Op n)) * star (P : Op n) := by simp only [mul_assoc]
        _ = (P : Op n) * blockOp cL iL HL *
            star (P : Op n) := by
          rw [conj_of_commute hRR (hov _ _ hKLz hURz).symm]
        _ = _ := by
          rw [hPc, star_blockOp, ← WeakLink.blockOp_mul, ← WeakLink.blockOp_mul, hdL,
            WeakLink.blockOp_diagonal]
    have hdz : Commute (Matrix.diagonal dR) (siteOp k0 (pauli 2)) := by
      rw [Anderson.siteOp_pauli_two]
      exact Matrix.commute_diagonal _ _
    have h2 : (P : Op n) * (R : Op n) *
        blockOp cR iR HR *
        (star (R : Op n) * star (P : Op n)) =
        Matrix.diagonal (fun s => dR (WeakLink.blockRes cR iR s)) := by
      calc _ = (P : Op n) * ((R : Op n) *
            blockOp cR iR HR *
            star (R : Op n)) * star (P : Op n) := by simp only [mul_assoc]
        _ = (P : Op n) * blockOp cR iR (Matrix.diagonal dR) * star (P : Op n) := by
          rw [hRc, star_blockOp, ← WeakLink.blockOp_mul, ← WeakLink.blockOp_mul, hdR]
        _ = blockOp cR iR (Matrix.diagonal dR) := conj_of_commute hPP (hov _ _ hULz hdz)
        _ = _ := WeakLink.blockOp_diagonal cR iR dR
    have hS : siteT n (fun _ => κ) c =
        (κ : ℂ) • siteOp zc (pauli 2) := by
      have hz : zc = ⟨c, by omega⟩ := Fin.ext hzc
      simp only [siteT, show c < n by omega, ↓reduceDIte, hz]
    have h3 : (P : Op n) * (R : Op n) * siteT n (fun _ => κ) c *
        (star (R : Op n) * star (P : Op n)) =
        (κ : ℂ) • Matrix.diagonal (fun s : Config n => Anderson.zsign (s zc)) := by
      rw [← hUs, hS, conj_of_commute (by rw [← hUc]; exact Unitary.coe_mul_star_self (P * R))
        (hUz.smul_right _), Anderson.siteOp_pauli_two]
    rw [hsplit, hUc, hUs, mul_sub,
      mul_add, sub_mul, add_mul, h1, h2, h3]
    ext s t
    by_cases h : s = t
    · subst h
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ h]
  · -- frozen sites
    intro k hk
    rw [hUc]
    rcases lt_trichotomy k.val c with hlt | heq | hgt
    · refine Commute.mul_left ?_ (hRout k hlt _)
      obtain ⟨kL, hkL⟩ : ∃ kL : Fin (cL.blocksFun iL), kL.val = k.val :=
        ⟨⟨k.val, by rw [hLw]; omega⟩, rfl⟩
      have ek : cL.embedding iL kL = k := Fin.ext (by rw [Composition.coe_embedding, hL0]; omega)
      have hz : left kL.val := hkL ▸ hleft k.val hlt hk
      rw [hPc, ← ek, ← blockOp_siteOp]
      exact blockOp_commute_of cL iL (hcL kL hz)
    · have : k = zc := Fin.ext (by omega)
      rw [this]
      exact hPz.mul_left hRz
    · refine Commute.mul_left (hPout k hgt _) ?_
      obtain ⟨kR, hkR⟩ : ∃ kR : Fin (cR.blocksFun iR), kR.val = k.val - c :=
        ⟨⟨k.val - c, by rw [hRw]; have := k.isLt; omega⟩, rfl⟩
      have ek : cR.embedding iR kR = k := Fin.ext (by rw [Composition.coe_embedding, hR0]; omega)
      have hz : right kR.val := hkR ▸ hright k.val hgt hk
      rw [hRc, ← ek, ← blockOp_siteOp]
      exact blockOp_commute_of cR iR (hcR kR hz)
  · -- dressed operators
    intro x a r hclear
    have hclL (y : ℕ) (hy : y = o + x.val) : ClearFor bad ω (cL.blocksFun iL) y r := by
      subst hy
      exact fun m hm => hclear m (hm.trans (by rw [hLw]; omega))
    have hclR (y : ℕ) (hy : y = o + x.val) : ClearFor bad ω (cR.blocksFun iR) y r := by
      subst hy
      exact fun m hm => hclear m (hm.trans (by rw [hRw]; omega))
    have hwL : cL.blocksFun iL ≤ n - 1 := by rw [hLw]; omega
    have hwR : cR.blocksFun iR ≤ n - 1 := by rw [hRw]; omega
    rcases lt_trichotomy x.val c with hlt | heq | hgt
    · obtain ⟨xL, hxL⟩ : ∃ xL : Fin (cL.blocksFun iL), xL.val = x.val :=
        ⟨⟨x.val, by rw [hLw]; omega⟩, rfl⟩
      have ex : cL.embedding iL xL = x := Fin.ext (by rw [Composition.coe_embedding, hL0]; omega)
      obtain ⟨A, hA, hAe⟩ := haL xL a r (hclL _ (by rw [hxL]))
      refine ⟨blockOp cL iL A, ?_, ?_⟩
      · rw [← ex]; exact supported_block cL iL xL r A hA
      · rw [← ex, hlbitL xL a (fun h => by rw [h] at hxL; omega), ← blockOp_sub]
        refine (norm_blockOp_le cL iL _).trans (hAe.trans ?_)
        have e1 : (xL.val = 0 ∨ xL.val + 1 = cL.blocksFun iL) ↔
            ((cL.embedding iL xL).val = 0 ∨ (cL.embedding iL xL).val + 1 = n) := by
          rw [ex]; omega
        have e2 : wt xL = wt (cL.embedding iL xL) := by
          unfold wt
          simp only [e1]
        rw [e2]
        exact mul_le_mul_of_nonneg_left (err_mono r hwL)
          (zero_le_one.trans (one_le_wt _))
    · -- the shared site
      have hxz : x = zc := Fin.ext (by omega)
      rw [hxz]
      have hw3 : wt zc = 3 := by
        unfold wt
        have : ¬ (zc.val = 0 ∨ zc.val + 1 = n) := by omega
        simp only [this, ↓reduceIte]
      rw [hw3]
      have hz2 : lbit (P * R) zc 2 = siteOp zc (pauli 2) := by
        unfold lbit
        rw [hUc]
        exact conj'_of_commute hUU' hUz
      have hsite (Q : Matrix (Fin 2) (Fin 2) ℂ) : supported zc r (siteOp zc Q) := by
        intro y hy Q'
        refine Anderson.siteOp_commute (fun h => hy ?_) _ _
        rw [← h]
        simp [ball]
      obtain ⟨AL, hAL, hALe⟩ := haL kc 0 r (hclL _ (by rw [hkc]; omega))
      obtain ⟨AR, hAR, hARe⟩ := haR k0 0 r (hclR _ (by rw [hk0]; omega))
      have hALs : supported zc r (blockOp cL iL AL) := by
        have := supported_block cL iL kc r AL hAL
        rwa [ekc] at this
      have hARs : supported zc r (blockOp cR iR AR) := by
        have := supported_block cR iR k0 r AR hAR
        rwa [ek0] at this
      have hwkc : wt kc = 1 := by
        unfold wt
        have : kc.val = 0 ∨ kc.val + 1 = cL.blocksFun iL := Or.inr (by rw [hkc, hLw])
        simp only [this, ↓reduceIte]
      have hwk0 : wt k0 = 1 := by
        unfold wt
        have : k0.val = 0 ∨ k0.val + 1 = cR.blocksFun iR := Or.inl hk0
        simp only [this, ↓reduceIte]
      rw [hwkc, one_mul] at hALe
      rw [hwk0, one_mul] at hARe
      have he1 := err_le_one r (n - 1)
      have he0 := err_nonneg r (n - 1)
      have heL : ‖blockOp cL iL (lbit UL kc 0) - blockOp cL iL AL‖ ≤ err r (n - 1) := by
        rw [← blockOp_sub]
        exact (norm_blockOp_le cL iL _).trans (hALe.trans (err_mono r hwL))
      have heR : ‖blockOp cR iR (lbit UR k0 0) - blockOp cR iR AR‖ ≤ err r (n - 1) := by
        rw [← blockOp_sub]
        exact (norm_blockOp_le cR iR _).trans (hARe.trans (err_mono r hwR))
      -- the dressed `σ^x` of the shared site
      have hform : lbit (P * R) zc 0 = blockOp cR iR (lbit UR k0 0) *
          (siteOp zc (pauli 0) * blockOp cL iL (lbit UL kc 0)) := by
        have hD := commute_x_lbit UL kc hULz
        have hBD : blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0) =
            siteOp zc (pauli 0) * blockOp cL iL (lbit UL kc 0) := by
          rw [WeakLink.blockOp_mul, blockOp_siteOp, ekc]
        have hcomm : Commute (blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0)) (R : Op n) :=
          hov _ _ hD hURz
        have hl : blockOp cL iL (lbit UL kc 0) =
            siteOp zc (pauli 0) * blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0) := by
          rw [hBD, ← mul_assoc, siteX_mul_self, one_mul]
        have h1 : star (P : Op n) * siteOp zc (pauli 0) * (P : Op n) =
            blockOp cL iL (lbit UL kc 0) := by
          have := lbit_blockUnit cL iL UL kc 0
          rw [ekc] at this
          exact this
        have h2 : star (R : Op n) * siteOp zc (pauli 0) * (R : Op n) =
            blockOp cR iR (lbit UR k0 0) := by
          have := lbit_blockUnit cR iR UR k0 0
          rw [ek0] at this
          exact this
        have hl0 : lbit (P * R) zc 0 = star (R : Op n) * star (P : Op n) * siteOp zc (pauli 0) *
            ((P : Op n) * (R : Op n)) := by
          unfold lbit
          rw [hUc, hUs]
        rw [hl0]
        calc star (R : Op n) * star (P : Op n) * siteOp zc (pauli 0) * ((P : Op n) * (R : Op n))
            = star (R : Op n) * (star (P : Op n) * siteOp zc (pauli 0) * (P : Op n)) *
                (R : Op n) := by simp only [mul_assoc]
          _ = star (R : Op n) * (siteOp zc (pauli 0) *
                blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0)) * (R : Op n) := by
              rw [h1, hl]
          _ = star (R : Op n) * siteOp zc (pauli 0) *
                (blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0) * (R : Op n)) := by
              simp only [mul_assoc]
          _ = star (R : Op n) * siteOp zc (pauli 0) *
                ((R : Op n) * blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0)) := by
              rw [hcomm.eq]
          _ = star (R : Op n) * siteOp zc (pauli 0) * (R : Op n) *
                blockOp cL iL (siteOp kc (pauli 0) * lbit UL kc 0) := by
              simp only [mul_assoc]
          _ = _ := by rw [h2, hBD]
      have h0 : approxWithin (P * R) zc 0 r (3 * err r (n - 1)) := by
        refine ⟨blockOp cR iR AR * (siteOp zc (pauli 0) * blockOp cL iL AL), ?_, ?_⟩
        · intro y hy Q
          exact (hARs y hy Q).mul_left ((hsite _ y hy Q).mul_left (hALs y hy Q))
        · rw [hform]
          have nX : ‖siteOp zc (pauli 0)‖ ≤ 1 := Anderson.norm_siteOp_pauli_le zc 0
          have nL : ‖blockOp cL iL (lbit UL kc 0)‖ ≤ 1 :=
            (norm_blockOp_le cL iL _).trans (WeakLink.norm_lbit_le_one UL kc 0)
          have nR : ‖blockOp cR iR (lbit UR k0 0)‖ ≤ 1 :=
            (norm_blockOp_le cR iR _).trans (WeakLink.norm_lbit_le_one UR k0 0)
          have nAR : ‖blockOp cR iR AR‖ ≤ 2 := by
            have := norm_sub_norm_le (blockOp cR iR AR) (blockOp cR iR (lbit UR k0 0))
            rw [norm_sub_rev] at this
            linarith
          have e : blockOp cR iR (lbit UR k0 0) *
                (siteOp zc (pauli 0) * blockOp cL iL (lbit UL kc 0)) -
              blockOp cR iR AR * (siteOp zc (pauli 0) * blockOp cL iL AL) =
              (blockOp cR iR (lbit UR k0 0) - blockOp cR iR AR) *
                (siteOp zc (pauli 0) * blockOp cL iL (lbit UL kc 0)) +
              blockOp cR iR AR * (siteOp zc (pauli 0) *
                (blockOp cL iL (lbit UL kc 0) - blockOp cL iL AL)) := by
            noncomm_ring
          rw [e]
          have t1 := norm_mul_le_of heR (norm_mul_le_of nX nL zero_le_one) he0
          have t2 := norm_mul_le_of nAR (norm_mul_le_of nX heL zero_le_one) zero_le_two
          refine (norm_add_le _ _).trans ?_
          linarith
      fin_cases a
      · exact h0
      · -- `σ^y = i σ^x σ^z`
        obtain ⟨A0, hA0, hA0e⟩ := h0
        have hy : lbit (P * R) zc 1 = Complex.I • (lbit (P * R) zc 0 * siteOp zc (pauli 2)) := by
          rw [← hz2]
          unfold lbit
          rw [pauli_one_eq', Anderson.siteOp_smul, ← MFI.siteOp_mul_siteOp, hUc]
          have hUU : (P : Op n) * (R : Op n) * star ((P : Op n) * (R : Op n)) = 1 := by
            rw [← hUc]; exact Unitary.coe_mul_star_self (P * R)
          calc star ((P : Op n) * (R : Op n)) *
                (Complex.I • (siteOp zc (pauli 0) * siteOp zc (pauli 2))) * ((P : Op n) * (R : Op n))
              = Complex.I • (star ((P : Op n) * (R : Op n)) * siteOp zc (pauli 0) *
                  (1 * (siteOp zc (pauli 2) * ((P : Op n) * (R : Op n))))) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, one_mul]
            _ = _ := by
                rw [← hUU]
                simp only [mul_assoc]
        refine ⟨Complex.I • (A0 * siteOp zc (pauli 2)), ?_, ?_⟩
        · intro y hy' Q
          exact ((hA0 y hy' Q).mul_left (hsite _ y hy' Q)).smul_left _
        · show ‖lbit (P * R) zc 1 - Complex.I • (A0 * siteOp zc (pauli 2))‖ ≤ _
          rw [hy, ← smul_sub, ← sub_mul, norm_smul, Complex.norm_I, one_mul]
          have := norm_mul_le_of hA0e (Anderson.norm_siteOp_pauli_le zc 2)
            (by positivity)
          linarith
      · refine ⟨siteOp zc (pauli 2), hsite _, ?_⟩
        show ‖lbit (P * R) zc 2 - siteOp zc (pauli 2)‖ ≤ _
        rw [hz2, sub_self, norm_zero]
        positivity
    · obtain ⟨xR, hxR⟩ : ∃ xR : Fin (cR.blocksFun iR), xR.val = x.val - c :=
        ⟨⟨x.val - c, by rw [hRw]; have := x.isLt; omega⟩, rfl⟩
      have ex : cR.embedding iR xR = x := Fin.ext (by rw [Composition.coe_embedding, hR0]; omega)
      obtain ⟨A, hA, hAe⟩ := haR xR a r (hclR _ (by rw [hxR]; omega))
      refine ⟨blockOp cR iR A, ?_, ?_⟩
      · rw [← ex]; exact supported_block cR iR xR r A hA
      · rw [← ex, hlbitR xR a (fun h => by rw [h] at hxR; omega), ← blockOp_sub]
        refine (norm_blockOp_le cR iR _).trans (hAe.trans ?_)
        have e1 : (xR.val = 0 ∨ xR.val + 1 = cR.blocksFun iR) ↔
            ((cR.embedding iR xR).val = 0 ∨ (cR.embedding iR xR).val + 1 = n) := by
          rw [ex]
          have := x.isLt
          omega
        have e2 : wt xR = wt (cR.embedding iR xR) := by
          unfold wt
          simp only [e1]
        rw [e2]
        exact mul_le_mul_of_nonneg_left (err_mono r hwR)
          (zero_le_one.trans (one_le_wt _))

omit [Site] in
theorem split_interval_basis {bad : ℕ → ℕ → Set Disorder} (ω : Disorder) (o n c : ℕ)
    (hc0 : 0 < c) (hcn : c+1 < n)
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c)
    {H : Op n} {HL : Op (cL.blocksFun iL)} {HR : Op (cR.blocksFun iR)}
    {mark left right : ℕ → Prop} (κ : ℝ)
    (hsplit : H = blockOp cL iL HL + blockOp cR iR HR - siteT n (fun _ => κ) c)
    (hleft : ∀ k, k < c → mark k → left k) (hright : ∀ k, c < k → mark k → right (k-c))
    (hlc : left c) (hrc : right 0)
    (hHL : ∀ k : Fin _, left k.val → Commute HL (siteOp k (pauli 2)))
    (hHR : ∀ k : Fin _, right k.val → Commute HR (siteOp k (pauli 2)))
    (UL : Matrix.unitaryGroup (Config (cL.blocksFun iL)) ℂ)
    (hUL : IntervalBasis bad ω o (cL.blocksFun iL) HL left (fun r => err r (cL.blocksFun iL)) UL)
    (UR : Matrix.unitaryGroup (Config (cR.blocksFun iR)) ℂ)
    (hUR : IntervalBasis bad ω (o + c) (cR.blocksFun iR) HR right (fun r => err r (cR.blocksFun iR)) UR) :
    ∃ U : Matrix.unitaryGroup (Config n) ℂ, IntervalBasis bad ω o n H mark (fun r => err r (n - 1)) U :=
  ⟨_, split_interval_basis_product ω o n c hc0 hcn cL iL hL0 hLw cR iR hR0 hRw κ
    hsplit hleft hright hlc hrc hHL hHR UL hUL UR hUR⟩

theorem split_step_product {bad : ℕ → ℕ → Set Disorder} (ω : Disorder) (o n c : ℕ) (fl fr : Bool) (N : ℕ) (hc0 : 0 < c)
    (hcn : c + 1 < n) (hfz : frz N (bondVar ω (o + c)))
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c)
    (UL : Matrix.unitaryGroup (Config (cL.blocksFun iL)) ℂ)
    (hUL : GoodEFor bad ω o (cL.blocksFun iL) fl true N (fun r => err r (cL.blocksFun iL)) UL)
    (UR : Matrix.unitaryGroup (Config (cR.blocksFun iR)) ℂ)
    (hUR : GoodEFor bad ω (o + c) (cR.blocksFun iR) true fr N (fun r => err r (cR.blocksFun iR)) UR) :
    GoodEFor bad ω o n fl fr N (fun r => err r (n - 1)) (blockUnit cL iL UL * blockUnit cR iR UR) := by
  apply split_interval_basis_product ω o n c hc0 hcn cL iL hL0 hLw cR iR hR0 hRw (field ω (o+c) 0)
    (hamI_split ω o n c fl fr N hc0 hcn hfz cL iL hL0 hLw cR iR hR0 hRw) _ _ _ _
    (fun k hk => hamI_commute_z k hk) (fun k hk => hamI_commute_z k hk) UL hUL UR hUR
  · intro k hk
    rintro (h | ⟨h,_⟩ | h)
    · exact Or.inl h
    · omega
    · exact Or.inr (Or.inr h)
  · intro k hk
    rintro (⟨h,_⟩ | ⟨h,hfr⟩ | h)
    · omega
    · exact Or.inr (Or.inl ⟨by rw [hRw]; omega,hfr⟩)
    · refine Or.inr (Or.inr ?_)
      rwa [show o+c+(k-c) = o+k by omega]
  · exact Or.inr (Or.inl ⟨by omega,rfl⟩)
  · exact Or.inl ⟨rfl,rfl⟩

theorem split_step {bad : ℕ → ℕ → Set Disorder} (ω : Disorder) (o n c : ℕ) (fl fr : Bool) (N : ℕ) (hc0 : 0 < c)
    (hcn : c + 1 < n) (hfz : frz N (bondVar ω (o + c)))
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c)
    (UL : Matrix.unitaryGroup (Config (cL.blocksFun iL)) ℂ)
    (hUL : GoodEFor bad ω o (cL.blocksFun iL) fl true N (fun r => err r (cL.blocksFun iL)) UL)
    (UR : Matrix.unitaryGroup (Config (cR.blocksFun iR)) ℂ)
    (hUR : GoodEFor bad ω (o + c) (cR.blocksFun iR) true fr N (fun r => err r (cR.blocksFun iR)) UR) :
    ∃ U : Matrix.unitaryGroup (Config n) ℂ, GoodEFor bad ω o n fl fr N (fun r => err r (n - 1)) U :=
  ⟨_, split_step_product ω o n c fl fr N hc0 hcn hfz cL iL hL0 hLw cR iR hR0 hRw UL hUL UR hUR⟩

end HeavyTail
