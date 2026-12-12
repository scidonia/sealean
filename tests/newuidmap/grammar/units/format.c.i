# 1 "units/format.c"
void write_mapping(unsigned char *pos, unsigned char *end, struct map_range *mappings, unsigned long ranges) {
  unsigned long idx;
  struct map_range *mapping;
  mapping = mappings;
  for (idx = 0; idx < ranges; idx++, mapping++) {
    pos = seprintf(pos, end, "%lu %lu %lu\n", mapping->upper, mapping->lower, mapping->count);
  }
}
