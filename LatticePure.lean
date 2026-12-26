import LatticeFourier

/-! Pure lattice states (no helper register), and what the Fourier circuit's point register really is. -/

open Finset LatticeFourier

namespace LatticeFourier

variable {m d k : ℕ} [NeZero m]

/-- Reduction Z^d → (Z/m)^d. -/
def red (m d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] V m d where
  toFun w i := (w i : ZMod m)
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; simp

lemma red_surj : Function.Surjective (red m d) := by
  intro x
  choose w hw using fun i => ZMod.intCast_surjective (x i)
  exact ⟨w, funext hw⟩

/-- STRUCTURE THEOREM. Every subgroup of (Z/m)^d, for every m, becomes a product of
one-coordinate subgroups after an invertible change of coordinates. -/
theorem lattice_decomposition (H : AddSubgroup (V m d)) :
    ∃ (e : V m d ≃+ V m d) (g : Fin d → ℕ), (∀ i, g i ∣ m) ∧
      H = (AddSubgroup.pi Set.univ
            (fun i => AddSubgroup.zmultiples ((g i : ℕ) : ZMod m))).map e.toAddMonoidHom := by
  classical
  let Λ : Submodule ℤ (Fin d → ℤ) := H.toIntSubmodule.comap (red m d)
  have memΛ : ∀ w, w ∈ Λ ↔ red m d w ∈ H := fun w => Iff.rfl
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have mmem : ∀ w : Fin d → ℤ, (m : ℤ) • w ∈ Λ := by
    intro w
    rw [memΛ]
    have : red m d ((m : ℤ) • w) = 0 := by
      funext i; simp [red]
    rw [this]; exact H.zero_mem
  have hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin d → ℤ) := by
    refine le_antisymm (Submodule.finrank_le Λ) ?_
    let f : (Fin d → ℤ) →ₗ[ℤ] Λ :=
      LinearMap.codRestrict Λ ((m : ℤ) • LinearMap.id) (fun w => mmem w)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    intro a b hab
    have := congrArg Subtype.val hab
    funext i
    have hi := congrFun this i
    simp [f] at hi
    exact hi.resolve_right (NeZero.ne m)
  obtain ⟨b', a, ab', snf⟩ :=
    Λ.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ (Fin d)) hrank
  -- every diagonal entry divides m
  have hdiv : ∀ i, a i ∣ (m : ℤ) := by
    intro i
    set z : Λ := ⟨(m : ℤ) • b' i, mmem _⟩ with hz
    have h1 : (z : Fin d → ℤ) = ∑ j, (ab'.repr z j * a j) • b' j := by
      have := congrArg Subtype.val (ab'.sum_repr z)
      rw [AddSubmonoidClass.coe_finsetSum] at this
      conv_lhs => rw [← this]
      refine sum_congr rfl (fun j _ => ?_)
      rw [SetLike.val_smul, snf, smul_smul]
    have h2 := congrArg (fun w => b'.repr w i) h1
    simp only [b'.repr_sum_self] at h2
    rw [show (z : Fin d → ℤ) = (m : ℤ) • b' i from rfl, map_smul, b'.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h2
    exact Dvd.intro_left _ h2.symm
  -- change of coordinates mod m
  let U : V m d →+ V m d :=
    { toFun := fun c => ∑ i, c i • red m d (b' i)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul, sum_add_distrib] }
  have Ucast : ∀ n : Fin d → ℤ, U (red m d n) = red m d (∑ i, n i • b' i) := by
    intro n
    rw [map_sum]
    show ∑ i, (red m d n i) • red m d (b' i) = _
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul]
    show ((n i : ZMod m)) • red m d (b' i) = _
    rw [Int.cast_smul_eq_zsmul]
  have Usurj : Function.Surjective U := by
    intro x
    obtain ⟨w, rfl⟩ := red_surj x
    exact ⟨red m d (fun i => b'.repr w i), by rw [Ucast, b'.sum_repr]⟩
  have Ubij : Function.Bijective U := ⟨Finite.injective_iff_surjective.2 Usurj, Usurj⟩
  let e : V m d ≃+ V m d := AddEquiv.ofBijective U Ubij
  refine ⟨e, fun i => (a i).natAbs, ?_, ?_⟩
  · intro i
    simpa using Int.natAbs_dvd_natAbs.2 (hdiv i)
  have gen_mem : ∀ (i : Fin d) (t : ZMod m),
      t ∈ AddSubgroup.zmultiples (((a i).natAbs : ℕ) : ZMod m)
        ↔ ∃ n : ℤ, ((n * a i : ℤ) : ZMod m) = t := by
    intro i t
    have : AddSubgroup.zmultiples (((a i).natAbs : ℕ) : ZMod m)
        = AddSubgroup.zmultiples ((a i : ℤ) : ZMod m) := by
      rcases Int.natAbs_eq (a i) with h | h
      · conv_rhs => rw [h]
        simp
      · conv_rhs => rw [h]
        simp
    rw [this, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr (fun n => ?_)
    rw [zsmul_eq_mul]; push_cast; rfl
  ext x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := red_surj x
    have hw : w ∈ Λ := hx
    set z : Λ := ⟨w, hw⟩ with hz
    let n : Fin d → ℤ := fun i => ab'.repr z i
    have hsum : w = ∑ i, (n i * a i) • b' i := by
      have := congrArg Subtype.val (ab'.sum_repr z)
      rw [AddSubmonoidClass.coe_finsetSum] at this
      conv_lhs => rw [show w = (z : Fin d → ℤ) from rfl, ← this]
      refine sum_congr rfl (fun j _ => ?_)
      rw [SetLike.val_smul, snf, smul_smul]
    refine ⟨red m d (fun i => n i * a i), ?_, ?_⟩
    · intro i _
      exact (gen_mem i _).2 ⟨n i, rfl⟩
    · show U _ = _
      rw [Ucast, ← hsum]
  · rintro ⟨c, hc, rfl⟩
    have : ∀ i, ∃ n : ℤ, ((n * a i : ℤ) : ZMod m) = c i :=
      fun i => (gen_mem i _).1 (hc i (Set.mem_univ i))
    choose n hn using this
    have hc' : c = red m d (fun i => n i * a i) := funext (fun i => (hn i).symm)
    show U c ∈ H
    rw [hc', Ucast]
    have : (∑ i, (n i * a i) • b' i) ∈ Λ := by
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [mul_smul, ← snf]
      exact Submodule.smul_mem _ _ (ab' i).2
    exact this

/-! ### The pure state -/

/-- The pure state Σ_{x∈H} |x⟩ / √|H|. -/
noncomputable def latticeState {G : Type*} [AddGroup G] (H : AddSubgroup G) (x : G) : ℂ :=
  open Classical in if x ∈ H then 1 / (Real.sqrt (Nat.card H) : ℂ) else 0

/-- A product state: coordinates prepared independently. -/
noncomputable def productState (H : Fin d → AddSubgroup (ZMod m)) (x : V m d) : ℂ :=
  ∏ i, latticeState (H i) (x i)

/-- The basis permutation |z⟩ ↦ |e z⟩ acting on amplitudes. -/
def permState (e : V m d ≃+ V m d) (ψ : V m d → ℂ) : V m d → ℂ := fun x => ψ (e.symm x)

/-- A basis permutation preserves the norm. -/
theorem permState_norm (e : V m d ≃+ V m d) (ψ : V m d → ℂ) :
    ∑ x, ‖permState e ψ x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 :=
  Equiv.sum_comp e.symm.toEquiv (fun x => ‖ψ x‖ ^ 2)

lemma productState_eq (H : Fin d → AddSubgroup (ZMod m)) :
    productState H = latticeState (AddSubgroup.pi Set.univ H) := by
  classical
  funext x
  have hcard : Nat.card (AddSubgroup.pi Set.univ H) = ∏ i, Nat.card (H i) := by
    rw [← Nat.card_pi]
    exact Nat.card_congr
      { toFun := fun y i => ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  unfold productState latticeState
  by_cases hx : x ∈ AddSubgroup.pi Set.univ H
  · have hi : ∀ i, x i ∈ H i := fun i => hx i (Set.mem_univ i)
    rw [if_pos hx, hcard]
    simp only [hi, if_true, one_div]
    rw [prod_inv_distrib, Nat.cast_prod, Real.sqrt_eq_rpow, ← Real.finsetProd_rpow _ _
      (fun i _ => Nat.cast_nonneg _), Complex.ofReal_prod]
    simp only [Real.sqrt_eq_rpow]
  · rw [if_neg hx]
    have : ∃ i, x i ∉ H i := by
      by_contra h
      push Not at h
      exact hx (fun i _ => h i)
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma permState_latticeState (e : V m d ≃+ V m d) (H : AddSubgroup (V m d)) :
    permState e (latticeState H) = latticeState (H.map e.toAddMonoidHom) := by
  classical
  funext x
  have hmem : x ∈ H.map e.toAddMonoidHom ↔ e.symm x ∈ H := by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro h; exact ⟨_, h, by simp⟩
  have hcard : Nat.card (H.map e.toAddMonoidHom) = Nat.card H :=
    (Nat.card_congr (e.addSubgroupMap H).toEquiv).symm
  unfold permState latticeState
  rw [hcard]
  exact if_congr hmem.symm rfl rfl

/-- MAIN THEOREM (pure state). For every basis and modulus: independent one-coordinate
states followed by one reversible basis permutation give exactly the pure lattice state.
There is no helper register. -/
theorem pure_lattice_state (B : Fin k → V m d) :
    ∃ (e : V m d ≃+ V m d) (g : Fin d → ℕ), (∀ i, g i ∣ m) ∧
      permState e (productState (fun i => AddSubgroup.zmultiples ((g i : ℕ) : ZMod m)))
        = latticeState (L B) := by
  obtain ⟨e, g, hg, h⟩ := lattice_decomposition (L B)
  exact ⟨e, g, hg, by rw [productState_eq, permState_latticeState, ← h]⟩

/-- Measurement probabilities of the pure state: uniform on H, zero elsewhere. -/
theorem latticeState_prob {G : Type*} [AddGroup G] (H : AddSubgroup G) (x : G)
    [Decidable (x ∈ H)] :
    ‖latticeState H x‖ ^ 2 = if x ∈ H then 1 / (Nat.card H : ℝ) else 0 := by
  unfold latticeState
  split_ifs
  · rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · simp

/-! ### The earlier Fourier circuit does NOT give the pure state -/

/-- Density matrix of the point register after tracing out the helper register. -/
noncomputable def rho (B : Fin k → V m d) (x x' : V m d) : ℂ :=
  ∑ s : V m k, final B (x, s) * (starRingEnd ℂ) (final B (x', s))

/-- Its diagonal is the measurement distribution. -/
lemma rho_diag (B : Fin k → V m d) (x : V m d) : rho B x x = (prob B x : ℂ) := by
  unfold rho prob
  push_cast
  exact sum_congr rfl (fun s _ => Complex.mul_conj' _)

/-- All off-diagonal entries vanish: the point register is a classical mixture. -/
theorem rho_offdiag (B : Fin k → V m d) {x x' : V m d} (hne : x ≠ x') : rho B x x' = 0 := by
  classical
  have key : ∑ s : V m k,
      (∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x y)) *
      (starRingEnd ℂ) (∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x' y)) = 0 := by
    have step : ∀ s : V m k,
        (∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x y)) *
        (starRingEnd ℂ) (∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x' y))
        = ∑ y ∈ univ.filter (fun y => syn B y = s),
            χ (dot x y) * ∑ h : ann (L B), χ (-dot x' (y + h.1)) := by
      intro s
      rw [map_sum, sum_mul]
      refine sum_congr rfl (fun y hy => ?_)
      congr 1
      have hy' : syn B y = s := (mem_filter.1 hy).2
      symm
      refine sum_bij (fun (h : ann (L B)) _ => y + h.1) ?_ ?_ ?_ ?_
      · intro h _
        have : syn B h.1 = 0 :=
          AddMonoidHom.mem_ker.1 (SetLike.le_def.1 (ann_eq_ker B).le h.2)
        simp [this, hy']
      · intro p _ q _ hpq
        exact Subtype.ext (add_left_cancel hpq)
      · intro z hz
        have hz' : syn B z = s := (mem_filter.1 hz).2
        refine ⟨⟨z - y, ?_⟩, mem_univ _, by simp⟩
        rw [ann_eq_ker, AddMonoidHom.mem_ker, map_sub, hz', hy', sub_self]
      · intro h _
        rw [conj_χ]
    simp_rw [step]
    rw [sum_fiberwise]
    have split : ∀ y : V m d, χ (dot x y) * ∑ h : ann (L B), χ (-dot x' (y + h.1))
        = χ (dot (x - x') y) * ∑ h : ann (L B), χ (-dot x' h.1) := by
      intro y
      rw [mul_sum, mul_sum]
      refine sum_congr rfl (fun h _ => ?_)
      rw [← χ_add, ← χ_add]
      congr 1
      have : dot (x - x') y = dot x y - dot x' y := by simp [dot, sub_mul, sum_sub_distrib]
      rw [this, dot_add_right]; ring
    simp_rw [split]
    rw [← sum_mul]
    have zero : ∑ y : V m d, χ (dot (x - x') y) = 0 := by
      have htop := char_sum (⊤ : AddSubgroup (V m d)) (x - x')
      have hsum : ∑ y : V m d, χ (dot (x - x') y)
          = ∑ t : (⊤ : AddSubgroup (V m d)), χ (dot (x - x') t.1) :=
        Fintype.sum_equiv AddSubgroup.topEquiv.symm.toEquiv _ _ (fun _ => rfl)
      rw [hsum, htop, if_neg]
      intro hh
      apply hne
      rw [← sub_eq_zero]
      funext i
      have := hh (Pi.single i 1) trivial
      rw [dot_comm] at this
      simpa [dot, Pi.single_apply, mul_ite] using this
    rw [zero, zero_mul]
  unfold rho
  have : ∀ s, final B (x, s) * (starRingEnd ℂ) (final B (x', s))
      = ((∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x y)) *
        (starRingEnd ℂ) (∑ y ∈ univ.filter (fun y => syn B y = s), χ (dot x' y)))
        / ((m : ℂ) ^ d) ^ 2 := by
    intro s
    rw [final_apply, final_apply, map_div₀, map_pow, map_natCast]; ring
  simp_rw [this]
  rw [← sum_div, key, zero_div]

/-- Whenever the lattice has two distinct points, the Fourier circuit's point register
differs from the pure lattice state. -/
theorem fourier_not_pure (B : Fin k → V m d) {x x' : V m d}
    (hx : x ∈ L B) (hx' : x' ∈ L B) (hne : x ≠ x') :
    rho B x x' ≠ latticeState (L B) x * (starRingEnd ℂ) (latticeState (L B) x') := by
  classical
  rw [rho_offdiag B hne]
  have h0 : (Real.sqrt (Nat.card (L B)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg _), Nat.cast_eq_zero]
    exact Nat.card_pos.ne'
  unfold latticeState
  rw [if_pos hx, if_pos hx']
  exact (mul_ne_zero (one_div_ne_zero h0)
    (by rw [Ne, map_eq_zero]; exact one_div_ne_zero h0)).symm

/-! ### Pure state AND interference: Fourier transform of the annihilator state -/

/-- QFT |H^⊥⟩ = |H⟩, exactly, as pure states. Outside H the amplitudes cancel. -/
theorem fourier_annihilator_state (H : AddSubgroup (V m d)) (x : V m d) :
    (Fmat m d).mulVec (latticeState (ann H)) x = latticeState H x := by
  classical
  have step : (Fmat m d).mulVec (latticeState (ann H)) x
      = (∑ h : ann H, χ (dot x h.1)) /
        ((Real.sqrt ((m : ℝ) ^ d) : ℂ) * (Real.sqrt (Nat.card (ann H)) : ℂ)) := by
    unfold Matrix.mulVec dotProduct
    have : ∀ y, Fmat m d x y * latticeState (ann H) y
        = if y ∈ ann H then χ (dot x y) /
            ((Real.sqrt ((m : ℝ) ^ d) : ℂ) * (Real.sqrt (Nat.card (ann H)) : ℂ)) else 0 := by
      intro y
      unfold Fmat latticeState
      split_ifs
      · rw [div_mul_div_comm, mul_one]
      · rw [mul_zero]
    simp_rw [this]
    rw [← sum_filter, ← sum_div]
    congr 1
    exact sum_subtype _ (fun y => by simp) (fun y => χ (dot x y))
  rw [step, char_sum, ann_ann]
  unfold latticeState
  split_ifs with hx
  swap
  · rw [zero_div]
  have hc : (Nat.card H : ℝ) * (Nat.card (ann H) : ℝ) = (m : ℝ) ^ d := by
    exact_mod_cast card_mul_card_ann H
  have hK : (0:ℝ) < Nat.card (ann H) := by exact_mod_cast Nat.card_pos
  have hL : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  rw [← Nat.card_eq_fintype_card, ← hc, Real.sqrt_mul hL.le]
  have key : (Nat.card (ann H) : ℝ) /
      (Real.sqrt (Nat.card H) * Real.sqrt (Nat.card (ann H))
        * Real.sqrt (Nat.card (ann H))) = 1 / Real.sqrt (Nat.card H) := by
    rw [mul_assoc, Real.mul_self_sqrt hK.le]
    have := (Real.sqrt_pos.2 hL).ne'
    field_simp
  exact_mod_cast key

end LatticeFourier
