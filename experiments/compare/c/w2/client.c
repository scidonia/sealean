uint32_t fifo_transfer(uint32_t *src_slots, uint32_t *src_ctrl, uint32_t src_cap,
                       uint32_t *dst_slots, uint32_t *dst_ctrl, uint32_t dst_cap,
                       uint32_t *tmp, uint32_t n) {
  uint32_t i = 0;
  uint32_t st = 0;
  uint32_t sz = 0;
  while (i < n) {
    sz = fifo_size(dst_ctrl);
    if (sz >= dst_cap) { return i; }
    st = fifo_pop(src_slots, src_ctrl, src_cap, tmp);
    if (st != 0) { return i; }
    st = fifo_push(dst_slots, dst_ctrl, dst_cap, tmp[0]);
    if (st != 0) { return i; }
    i = i + 1;
  }
  return i;
}
