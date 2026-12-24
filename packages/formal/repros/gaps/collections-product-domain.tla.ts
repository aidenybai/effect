// `tla collections-product-domain.tla.ts` stops with "the identifier right is either undefined or not an operator".
// It should pass, as it does with `Keys == {<<1, 1>>, <<2, 1>>}` in place of the product.
let count = 0
export const flip = () => {
  count = 1 - count
}

/** @refines ./collections_product_domain.tla */
export const refinesProduct = () => ({ left: new Map([[[1, 1], 0], [[2, 1], 0]]), right: [new Set()] })
