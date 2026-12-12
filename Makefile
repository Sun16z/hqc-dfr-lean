CC ?= gcc
CFLAGS ?= -O2 -Wall -Wextra
BUILD_DIR := build

.PHONY: verify-walsh verify-mds check-c clean

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

verify-walsh: $(BUILD_DIR)
	$(CC) $(CFLAGS) scripts/verify_walsh_q.c -lm -o $(BUILD_DIR)/verify_walsh_q
	./$(BUILD_DIR)/verify_walsh_q

verify-mds: $(BUILD_DIR)
	$(CC) $(CFLAGS) scripts/certify_mds_outward.c -lm -o $(BUILD_DIR)/certify_mds_outward
	./$(BUILD_DIR)/certify_mds_outward

check-c: verify-walsh verify-mds

clean:
	rm -rf $(BUILD_DIR)
