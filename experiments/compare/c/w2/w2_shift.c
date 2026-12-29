typedef unsigned int uint32_t;

uint32_t shift_fifo_init(uint32_t *ctrl, uint32_t cap) {
  if (cap == 0) { return 3; }
  ctrl[0] = 0;
  ctrl[1] = 0;
  return 0;
}

uint32_t shift_fifo_size(uint32_t *ctrl) {
  return ctrl[1];
}

uint32_t shift_fifo_push(uint32_t *slots, uint32_t *ctrl, uint32_t cap, uint32_t v) {
  uint32_t count = ctrl[1];
  if (cap == 0) { return 3; }
  if (count >= cap) { return 1; }
  slots[count] = v;
  ctrl[1] = count + 1;
  return 0;
}

uint32_t shift_fifo_pop(uint32_t *slots, uint32_t *ctrl, uint32_t cap, uint32_t *out) {
  uint32_t count = ctrl[1];
  uint32_t i = 0;
  uint32_t v = 0;
  if (cap == 0) { return 3; }
  if (count == 0) { return 2; }
  v = slots[0];
  out[0] = v;
  i = 0;
  while (i + 1 < count) {
    slots[i] = slots[i + 1];
    i = i + 1;
  }
  ctrl[1] = count - 1;
  return 0;
}

uint32_t fifo_init(uint32_t *slots, uint32_t *ctrl, uint32_t cap) {
  uint32_t r = 0;
  r = shift_fifo_init(ctrl, cap);
  return r;
}
uint32_t fifo_size(uint32_t *ctrl) {
  uint32_t r = 0;
  r = shift_fifo_size(ctrl);
  return r;
}
uint32_t fifo_push(uint32_t *slots, uint32_t *ctrl, uint32_t cap, uint32_t v) {
  uint32_t r = 0;
  r = shift_fifo_push(slots, ctrl, cap, v);
  return r;
}
uint32_t fifo_pop(uint32_t *slots, uint32_t *ctrl, uint32_t cap, uint32_t *out) {
  uint32_t r = 0;
  r = shift_fifo_pop(slots, ctrl, cap, out);
  return r;
}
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
